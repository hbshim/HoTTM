"""Build the browsable Obsidian reference from Rocq's outline and .glob data."""

import gzip
import hashlib
import html
import json
import re
from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from collect import PREFIX, ROOT
from rules import Rule, index_rules, section as computation_section

MARKED = re.compile(r"\x1e([^\x1f]+)\x1f([^\x1d]*)\x1d")
IDENT = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*\Z")
HEADER = "---\ncssclasses: [hottm-math-reference]\n---\n\n"
PLAIN = {
    "assumption",
    "universe",
    "scope",
    "notation",
    "inductive",
    "scheme",
    "definition",
    "open definition",
    "statement",
    "ProdInductive",
    "HigherInductive",
    "NumberNotation",
    "include",
}
BASE = "https://github.com/hbshim/HoTTM"
# Raw Markdown syntax must never reinterpret a Rocq binder, subscript or operator.
TRANSLATE = {ord(c): f"&#{ord(c)};" for c in "\\*_[]\x60$|^~#"}
OFFSET = len(PREFIX)


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


def escaped(value):
    return html.escape(value, quote=False).translate(TRANSLATE)


def wikilink(target, label):
    shown = html.unescape(label)
    trimmed = shown.strip()
    if not trimmed:
        return label
    if trimmed != shown:
        lead = len(shown) - len(shown.lstrip())
        return shown[:lead] + wikilink(target, trimmed) + shown[len(shown.rstrip()) :]
    if "]]" in shown or "[[" in shown or "|" in shown:
        from urllib.parse import quote

        file, sep, anchor = target.partition("#")
        return (
            "["
            + escaped(shown)
            + "]("
            + quote("/" + file + ".md")
            + ("#" + quote(anchor, safe="^") if sep else "")
            + ")"
        )
    return "[[" + target + "|" + shown + "]]"


def source_url(rev, path, line=None, end=None):
    anchor = f"#L{line}" if line else ""
    if end and end != line:
        anchor += f"-L{end}"
    return f"{BASE}/blob/{rev}/{path}{anchor}"


def full(lib, ns, name):
    return ".".join(p for p in (lib, ns, name) if p != "<>")


@dataclass
class Decl:
    name: str
    kind: str
    typ: str
    universe: str = ""
    body: str = ""
    reading_type: str = ""
    ident: str = ""
    annotation: str = ""
    line: int = 0
    page: str = ""
    evidence: str = ""

    def signature(self):
        # Ignore layout and qualification chosen for DISPLAY. Retain the kernel target.
        content = MARKED.sub(lambda m: m[1], self.typ) + "\n" + self.universe
        return digest(" ".join(content.split()))

    def fingerprint(self):
        def canonical(value):
            return " ".join(
                MARKED.sub(lambda m: m[1], value).replace(self.name, "<self>").split()
            )

        return digest(
            self.kind
            + "\n"
            + canonical(self.typ)
            + "\n"
            + canonical(self.universe)
            + "\n"
            + canonical(self.evidence or self.body)
        )

    def short(self):
        return (
            self.name.rsplit(".", 1)[-1]
            if not self.name.startswith("notation:")
            else self.typ.splitlines()[0][:72]
        )


@dataclass
class Sentence:
    a: int
    b: int
    kind: str
    items: list = field(default_factory=list)
    names: list = field(default_factory=list)


class Page:
    def __init__(self, path, item):
        self.path = path
        self.lib = item["lib"]
        self.expected_failure = item.get("expected_failure")
        self.rule_hypotheses = {r[1]: tuple(r[2:]) for r in item["rows"] if r[0] == "hypotheses"}
        self.binder_groups = {r[1]: r[2] for r in item["rows"] if r[0] == "binders"}
        self.literal_fields = {r[1]: r[2:] for r in item["rows"] if r[0] == "literal"}
        self.rules = [Rule.from_row(row) for row in item["rows"] if row[0] == "computation"]
        self.stem = str(Path(path).with_suffix(""))
        self.source = (ROOT / path).read_bytes()
        if hashlib.sha256(self.source).hexdigest() != item["sha"]:
            raise ValueError(f"Source changed since extraction: {path}")
        self.newlines = [p.start() for p in re.finditer(b"\n", self.source)]
        spans = {}
        for row in item["rows"]:
            if row[0] == "sentence":
                _, aa, bb, k = row
                a, b = int(aa) - OFFSET, int(bb) - OFFSET
                if 0 <= a < b <= len(self.source):
                    spans[a] = Sentence(a, b, k)
        self.sentences = sorted(spans.values(), key=lambda x: x.a)
        starts = [x.a for x in self.sentences]
        self.refs = []
        at = defaultdict(list)
        for line in item["glob"].splitlines()[2:]:
            fields = line.split(" ")
            if not fields or not fields[0]:
                continue
            is_ref = fields[0].startswith("R") and fields[0][1:2].isdigit()
            if is_ref and len(fields) == 5:
                pos, lib, ns, name, kind = fields
                p, q = map(int, pos[1:].split(":"))
            elif len(fields) == 4 and ":" in fields[1]:
                kind, pos, ns, name = fields
                p, q = map(int, pos.split(":"))
                lib = self.lib
            else:
                continue
            p, q = p - OFFSET, q + 1 - OFFSET
            if not (0 <= p < q <= len(self.source)):
                continue
            entry = full(lib, ns, name)
            if kind == "not":
                entry = "notation:" + entry
            if is_ref:
                self.refs.append((p, q, lib, entry, name, kind))
                continue
            j = bisect_right(starts, p) - 1
            if j < 0 or q > self.sentences[j].b:
                continue
            sen = self.sentences[j]
            token = self.source[p:q].decode(errors="replace")
            if (
                kind in {"not", "abbrev"}
                and sen.kind == "notation"
                and all(d.name != entry for d in sen.items)
            ):
                sen.items.append(Decl(entry, kind, self.text(sen)))
            if token == name:
                sen.names.append(entry)
                at[entry].append(sen)
        self.refs.sort(key=lambda row: row[:2])
        self.ref_starts = [r[0] for r in self.refs]
        for row in item["rows"]:
            if row[0] != "declaration":
                continue
            _, name, kind, aa, bb, typ, univ, body, *reading = row
            sen = spans.get(int(aa) - OFFSET)
            if name in at:
                real = [x for x in at[name] if x.kind in PLAIN]
                if len(real) == 1:
                    sen = real[0]
            if sen is None:
                raise ValueError(f"Rocq returned no generating sentence for {name}")
            sen.items.append(
                Decl(name, kind, typ, univ, body, reading[0] if reading else typ)
            )
        self.sentences = [x for x in self.sentences if x.items or x.kind in PLAIN]
        for sen in self.sentences:
            for d in sen.items:
                d.line = self.line(sen.a)
                d.page = self.stem
                if sen.kind == "definition" and d.name in sen.names:
                    d.evidence = re.sub(
                        r"(?<![\w'])" + re.escape(d.short()) + r"(?![\w'])",
                        "<self>",
                        self.text(sen),
                    )

    def text(self, sen):
        return self.source[sen.a : sen.b].decode()

    def line(self, position):
        return 1 + bisect_right(self.newlines, position)


def install_ids(decls, previous, renames):
    old = previous.get("decls", {})
    history = previous.get("retired", {})
    known = {**history, **old}
    matched = {key: key for key in decls if key in known}
    for before, after in renames.items():
        if (
            before not in known
            or after not in decls
            or before in decls
            or after in matched
        ):
            raise ValueError(
                f"Invalid or conflicting declaration association {before} → {after}"
            )
        matched[after] = before

    def groups(keys, fingerprint):
        result = defaultdict(list)
        for key in keys:
            result[fingerprint(key)].append(key)
        return result

    missing = groups(set(old) - set(matched.values()), lambda k: old[k]["fingerprint"])
    fresh = groups(set(decls) - set(matched), lambda k: decls[k].fingerprint())
    for fp in missing.keys() & fresh.keys():
        if len(missing[fp]) == len(fresh[fp]) == 1:
            before, after = missing[fp][0], fresh[fp][0]
            # A moved name or a rename within one source is evidence of identity.
            if (
                old[before]["page"] == decls[after].page
                or before.split(".")[-1] == after.split(".")[-1]
            ):
                matched[after] = before
    records = {}
    for name, d in decls.items():
        prior = known.get(matched.get(name))
        d.ident = prior["id"] if prior else "d-" + digest(name)[:16]
        slug = re.sub(r"[^a-zA-Z0-9_'-]+", "-", d.short()).strip("-")[:65] or "notation"
        d.annotation = (
            prior["annotation"] if prior else "Annotations/" + slug + " " + d.ident[2:]
        )
        records[name] = {
            "id": d.ident,
            "annotation": d.annotation,
            "page": d.page,
            "line": d.line,
            "signature": d.signature(),
            "fingerprint": d.fingerprint(),
        }
    if len({r["id"] for r in records.values()}) != len(records):
        raise ValueError("A declaration anchor would be assigned twice")
    retired = {k: v for k, v in known.items() if k not in matched.values()}
    changed = sorted(
        k for k in matched if known[matched[k]]["signature"] != records[k]["signature"]
    )
    movements = sorted(
        (v, k)
        for k, v in matched.items()
        if k != v or known[v]["page"] != records[k]["page"]
    )
    return records, retired, changed, movements, sorted(set(decls) - set(matched))


class Reference:
    def __init__(self, pages, folder, rev):
        self.pages = pages
        self.folder = folder
        self.rev = rev
        self.by_lib = {p.lib: p for p in pages}
        self.decls = {}
        self.by_short = defaultdict(list)
        self.unresolved = Counter()
        self.links = 0
        for p in pages:
            for sen in p.sentences:
                for d in sen.items:
                    if d.name in self.decls:
                        # Later lexical rebindings of a notation have the same .glob key.
                        if d.kind not in ("not", "abbrev"):
                            raise ValueError(f"Duplicate kernel name {d.name}")
                        d.name += "@" + str(d.line)
                    self.decls[d.name] = d
                    self.by_short[p.lib, d.name.rsplit(".", 1)[-1]].append(d)
        self.rules, self.eliminators = index_rules(pages, self.decls)
        self.extra = {}
        self.context = {}

    def wiki(self, path, label):
        return wikilink(self.folder + "/" + path, label)

    def link(self, d, shown):
        self.links += 1
        return self.wiki(d.page + "#^" + d.ident, shown)

    def declaration_link(self, name, label=None):
        d = self.decls.get(name)
        return self.link(d, escaped(label or d.short())) if d else None

    def marked(self, txt):
        pieces = []
        pos = 0
        for m in MARKED.finditer(txt):
            pieces.append(escaped(txt[pos : m.start()]))
            pieces.append(self.declaration_link(m[1], m[2]) or escaped(m[2]))
            pos = m.end()
        pieces.append(escaped(txt[pos:]))
        return "".join(pieces)

    def definition_source(self, name):
        d = self.decls[name]
        return "[Defining source](" + source_url(self.rev, d.page + ".v", d.line) + ")"

    def source_text(self, p, sen):
        choice = defaultdict(set)
        for ix in range(bisect_right(p.ref_starts, sen.a - 1), len(p.refs)):
            a, b, lib, name, short, kind = p.refs[ix]
            if a >= sen.b:
                break
            if b > sen.b or kind in {"lib", "mod", "modtype", "sec", "binder", "tac"}:
                continue
            raw = p.source[a:b].decode(errors="replace")
            d = self.decls.get(name)
            if kind == "not":
                if not d or ("'" + raw.strip() + "'") not in name or not raw.strip():
                    continue
            else:
                if kind in {"var", "meth"}:
                    if kind != "meth":
                        continue
                    short = short.split(":")[0]
                    possible = [f for f in sen.items if f.name.endswith("." + short)]
                    d = possible[0] if len(possible) == 1 else None
                if not IDENT.fullmatch(raw) or raw.rsplit(".", 1)[-1] != short:
                    continue
                if not d:
                    hits = [
                        f
                        for f in self.by_short[lib, short]
                        if f.name.endswith("." + raw)
                    ]
                    if len(hits) == 1:
                        d = hits[0]
                    elif lib in self.by_lib:
                        self.unresolved[p.path, p.line(a), raw] += 1
                if not d:
                    continue
            choice[a, b].add(d.name)
        pos = sen.a
        parts = []
        for (a, b), names in sorted(choice.items(), key=lambda x: (x[0][0], -x[0][1])):
            if a < pos or len(names) != 1:
                continue
            parts.append(escaped(p.source[pos:a].decode()))
            parts.append(
                self.link(
                    self.decls[next(iter(names))], escaped(p.source[a:b].decode())
                )
            )
            pos = b
        parts.append(escaped(p.source[pos : sen.b].decode()))
        return "".join(parts)

    @staticmethod
    def block(text, title="Declaration", folded=False):
        # Hard breaks and nonbreaking leading spaces survive both Markdown rendering
        # and proportional typesetting. Inline links remain ordinary Obsidian links.
        lines = []
        for line in text.split("\n"):
            lead = len(line) - len(line.lstrip(" "))
            indent = (
                '<span class="hottm-indent">' + "&nbsp;" * lead + "</span>"
                if lead
                else ""
            )
            lines.append("> " + indent + line[lead:] + "  ")
        return (
            "> [!hottm-declaration]"
            + ("- " if folded else " ")
            + title
            + "\n"
            + "\n".join(lines)
            + "\n"
        )

    def source_link(self, p, s):
        return (
            "[Source]("
            + source_url(self.rev, p.path, p.line(s.a), p.line(s.b - 1))
            + ")"
        )

    def render(self, p):
        page = [
            HEADER + "# " + Path(p.path).name,
            self.wiki("Index", "Mathematical outline")
            + " · [Source file]("
            + source_url(self.rev, p.path)
            + ")",
        ]
        if p.expected_failure is not None:
            page.append(
                "This is an expected-failure fixture for stock Rocq-Elpi 3.4. Rocq checks the preceding inductive declaration and confirms that the final derivation and lookup fail."
            )
        if not p.sentences:
            page.append(
                "This source exports infrastructure or runs checks. It introduces no mathematical declarations."
            )
        for s in p.sentences:
            original = p.text(s)
            is_script = s.kind not in PLAIN or bool(
                re.search(r"\bltac2?\s*:\s*\(", original)
            )
            is_proof = s.kind == "statement" or re.match(
                r"(?:#\[[^\n]*\]\s*)?(?:Local\s+)?(?:Theorem|Lemma|Fact|Remark|Corollary|Proposition|Example)\b",
                original,
            )
            if not s.items:
                if not is_script and (
                    s.kind != "statement" or not original.startswith("Goal ")
                ):
                    page.append(
                        self.source_link(p, s)
                        + "\n\n"
                        + self.block(self.source_text(p, s), s.kind.capitalize())
                    )
                continue
            main = next(
                (d for d in s.items if d.name in s.names and d.kind != "constructor"),
                s.items[0],
            )
            if s.kind in {"HigherInductive", "ProdInductive"}:
                owner = re.search(
                    r"\b(?:Higher|Prod)\s+Inductive\s+([^\W\d]\w*)", original
                )
                if owner:
                    main = next(
                        (d for d in s.items if d.name.endswith("." + owner[1])), main
                    )

            def heading(d, source=s):
                title = escaped(d.short())
                return (
                    "**"
                    + title
                    + "** · "
                    + self.source_link(p, source)
                    + " · "
                    + self.wiki(d.annotation, "Annotate")
                    + " ^"
                    + d.ident
                )

            page.append("### " + escaped(main.short()))
            page.append(heading(main))
            source_body = (
                s.kind == "definition"
                and ":=" in original
                and not is_script
                and not is_proof
            )
            source_visible = not is_script and not (is_proof and ":=" in original)
            if source_visible:
                page.append(self.block(self.source_text(p, s), "Declaration"))
            fields = p.literal_fields.get(main.name)
            if fields:
                owner = main.short()
                labels = [name.rsplit(".", 1)[-1] for name in fields]
                example = owner + ".literal {| " + "; ".join(label + " := _" for label in labels) + " |}"
                page.append(self.block(example, "Named-field construction"))
                page.append("Fields · " + " · ".join(
                    self.declaration_link(name, label) or f"`{label}`" for name, label in zip(fields, labels)))
            for d in [main] + [f for f in s.items if f is not main]:
                if d is not main:
                    page.append(heading(d))
                if d.kind not in {"abbrev", "not"}:
                    rules = computation_section(
                        d.name, self.rules, self.eliminators, self.declaration_link, self.definition_source,
                    )
                    if rules and source_visible and d is main:
                        page.append(rules)
                    if d.typ:
                        sig = self.marked(d.reading_type or d.typ)
                        page.append(
                            self.block(
                                sig,
                                "Exported type" if d is main else d.kind.capitalize(),
                                folded=d is main
                                and not is_script
                                and not (is_proof and ":=" in original),
                            )
                        )
                        if rules and not (source_visible and d is main):
                            page.append(rules)
                        if d.universe.strip():
                            detail = self.marked(d.typ)
                            if len(detail) > 4500:
                                note = "Signatures/" + p.stem + "/" + d.ident
                                self.extra[note + ".md"] = (
                                    HEADER
                                    + "# "
                                    + escaped(d.short())
                                    + "\n\n"
                                    + self.link(d, "Declaration")
                                    + "\n\n"
                                    + self.block(detail, "Exported type with universes")
                                    + "\n"
                                )
                                page.append(
                                    self.wiki(note, "Exported type with universes")
                                )
                            elif d.typ != d.reading_type:
                                page.append(
                                    self.block(
                                        detail, "Exported type with universes", True
                                    )
                                )
                            ctx = d.universe.strip()
                            if len(ctx) > 2800:
                                # Some arithmetic contexts contain several MB of constraints.
                                # Plain attachments keep this data outside Obsidian's Markdown index.
                                note = (
                                    "Universe contexts/"
                                    + p.stem
                                    + "/"
                                    + d.ident
                                    + ".txt"
                                )
                                self.extra[note] = d.universe
                                page.append(self.wiki(note, "Full universe context"))
                            else:
                                page.append(
                                    self.block(escaped(ctx), "Universe context", True)
                                )
                    if d.body and not is_proof and not (d is main and source_body):
                        body = self.marked(d.body)
                        if len(body) > 3200:
                            note = "Terms/" + p.stem + "/" + d.ident
                            self.extra[note + ".md"] = (
                                HEADER
                                + "# "
                                + escaped(d.short())
                                + "\n\n"
                                + self.link(d, "Declaration")
                                + "\n\n"
                                + self.block(body, "Elaborated body")
                                + "\n"
                            )
                            page.append(self.wiki(note, "Elaborated body"))
                        else:
                            page.append(self.block(body, "Elaborated body", True))
                if d.name in self.context:
                    page.append(self.context[d.name])
        return "\n\n".join(page) + "\n"


def load_pages(files):
    pages = []
    for path, file in sorted(files.items()):
        with gzip.open(file, "rt", encoding="utf-8") as stream:
            pages.append(Page(path, json.load(stream)))
    return pages
