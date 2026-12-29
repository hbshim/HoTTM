"""Regenerate a proof-free mathematical reading copy in an existing Obsidian vault."""

import argparse
import csv
import fcntl
import hashlib
import json
import os
import re
import tempfile
from collections import defaultdict
from pathlib import Path

from collect import HERE, ROOT, inventory, run, sources
from reference import (
    BASE,
    HEADER,
    Reference,
    digest,
    escaped,
    install_ids,
    load_pages,
    source_url,
)

STATE = ".hottm-reference.json"


def safe_path(root, relative):
    target = root / relative
    if (
        Path(relative).is_absolute()
        or ".." in Path(relative).parts
        or any(
            (root / parent).is_symlink()
            for parent in (Path(relative), *Path(relative).parents)
        )
        or not target.resolve().is_relative_to(root.resolve())
    ):
        raise ValueError(f"Unsafe reference path {relative!r}")
    return target


def replace(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def publish(root, pages, state, previous):
    old = previous.get("files", {})
    hashes = {p: digest(doc) for p, doc in pages.items()}
    changed = {}
    for rel in old.keys() | pages.keys():
        if rel.startswith("Annotations/"):
            raise ValueError(
                f"Handwritten directory is outside the generated inventory: {rel}"
            )
        dest = safe_path(root, rel)
        exists = dest.exists()
        current = hashlib.sha256(dest.read_bytes()).hexdigest() if exists else None
        if current == hashes.get(rel):
            continue
        if exists and (rel not in old or old[rel] != current):
            raise ValueError(
                f"Reference update stopped before writing: {dest} has local edits. "
                "Preserve them in the linked annotation or move this file before updating."
            )
        if rel in pages:
            changed[dest] = pages[rel].encode()
        elif exists:
            changed[dest] = None
    # Preflight every target before any replacement. Identical files are left alone.
    for dest, data in changed.items():
        if data is None:
            dest.unlink()
        else:
            replace(dest, data)
    state["files"] = hashes
    if state != previous:
        replace(
            root / STATE,
            json.dumps(
                state, ensure_ascii=False, sort_keys=True, separators=(",", ":")
            ).encode(),
        )
    return len(changed)


def notes(
    ref, records, retired, changed, moved, added, previous, index, aliases, replacements
):
    docs = {}
    wiki = ref.wiki
    diagrams = []
    contexts = []
    for file in sorted((HERE / "orientation").glob("*.md")):
        name = file.stem
        if name not in ref.decls:
            raise ValueError(
                f"Review the reading note for a renamed declaration: {name}"
            )
        d = ref.decls[name]
        title, body = file.read_text().strip().split("\n", 1)
        title = title.removeprefix("# ").strip()
        summary, sep, _ = body.strip().partition("\n\n\x60\x60\x60tikz")
        context = summary
        if sep:
            stem = "Diagrams/" + title
            docs[stem + ".md"] = (
                HEADER
                + "# "
                + title
                + "\n\n"
                + ref.link(d, escaped(name))
                + "\n\n"
                + body.strip()
                + "\n"
            )
            context += " " + wiki(stem, "Diagram")
            diagrams.append(wiki(stem, title))
        ref.context[name] = context
        contexts.append(ref.link(d, title))
    for p in ref.pages:
        docs[p.stem + ".md"] = ref.render(p)
    docs.update(ref.extra)
    docs["Diagrams.md"] = (
        HEADER + "# Diagrams\n\n" + "\n".join("- " + s for s in diagrams) + "\n"
    )
    docs["Mathematical context.md"] = (
        HEADER
        + "# Mathematical context\n\n"
        + "\n".join("- " + s for s in contexts)
        + "\n"
    )
    by_initial = defaultdict(list)
    for name, d in sorted(
        ref.decls.items(), key=lambda e: (e[1].short().casefold(), e[0])
    ):
        first = d.short()[:1].upper()
        group = first if re.fullmatch("[A-Z]", first) else "Symbols"
        by_initial[group].append("- " + ref.link(d, escaped(name)))
    for k, v in by_initial.items():
        docs["Names/" + k + ".md"] = HEADER + "# " + k + "\n\n" + "\n".join(v) + "\n"
    docs["Declarations.md"] = (
        HEADER
        + "# Declarations\n\n"
        + " · ".join(wiki("Names/" + k, k) for k in sorted(by_initial))
        + "\n"
    )

    def decl_row(k):
        return "- " + ref.link(ref.decls[k], escaped(k))

    change_doc = HEADER + "# Changes\n\n"
    if not previous:
        change_doc += "First inventory. Subsequent updates compare discharged types, universe contexts and qualified names.\n"
    elif previous.get("revision") == ref.rev and not (
        changed or added or moved or set(retired) != set(previous["retired"])
    ):
        change_doc = previous["changes"]
    else:
        change_doc += f"From [{previous['revision'][:9]}]({BASE}/commit/{previous['revision']}) to [{ref.rev[:9]}]({BASE}/commit/{ref.rev}).\n"
        for title, lines in [
            ("Changed signatures", list(map(decl_row, changed))),
            ("New declarations", list(map(decl_row, added))),
            (
                "Renamed or moved",
                [
                    "- " + escaped(a) + " → " + ref.link(ref.decls[b], escaped(b))
                    for a, b in moved
                ],
            ),
        ]:
            if lines:
                change_doc += "\n## " + title + "\n\n" + "\n".join(lines) + "\n"
        if not changed and not added and not moved:
            change_doc += "\nNo changes to current declaration signatures or names.\n"
    if retired:
        change_doc = change_doc.partition("\n## Former annotation addresses\n")[
            0
        ].partition("\n## Unresolved associations\n")[0]
        aliases_with_targets = []
        unresolved = []
        for old, address in sorted(retired.items()):
            line = (
                "- " + escaped(old) + " · " + wiki(address["annotation"], "Annotation")
            )
            target = current_name(old, replacements)
            if target in ref.decls:
                aliases_with_targets.append(
                    line + " · " + ref.link(ref.decls[target], escaped(target))
                )
            else:
                unresolved.append(line)
        for heading, lines in (
            ("Former annotation addresses", aliases_with_targets),
            ("Unresolved associations", unresolved),
        ):
            if lines:
                change_doc += "\n## " + heading + "\n\n" + "\n".join(lines) + "\n"
    docs["Changes.md"] = change_doc
    external = [p for p, lib in index.items() if lib is None]
    for path in external:
        docs[str(Path(path).with_suffix(".md"))] = (
            HEADER
            + "# "
            + Path(path).name
            + "\n\nArchived upstream Mathematical Components example. Its source is outside the active HoTTM toolchain. [Upstream example at this revision]("
            + source_url(ref.rev, path)
            + ")\n"
        )
    source_pages = {p.path: p for p in ref.pages}

    def source_note(path):
        return wiki(str(Path(path).with_suffix("")), escaped(path))

    sequence = []
    introduction = {}
    dependencies = (ROOT / "Foundation/Dependencies.md").read_text()
    for match in re.finditer(
        r"^\| (\d+) \| \[[^]]+\]\(([^)]+\.v)\) \| (.*?) \|$", dependencies, re.MULTILINE
    ):
        order, target, description = match.groups()
        p = (ROOT / "Foundation" / target).resolve().relative_to(ROOT).as_posix()
        if p not in source_pages or int(order) != len(sequence) + 1:
            raise ValueError("Inconsistent foundation sequence: " + p)
        sequence.append(p)

        def reference_link(m):
            label, rel = m.groups()
            path = (ROOT / "Foundation" / rel).resolve().relative_to(ROOT).as_posix()
            return (
                wiki(str(Path(path).with_suffix("")), label)
                if path in source_pages
                else "[" + label + "](" + source_url(ref.rev, path) + ")"
            )

        introduction[p] = re.sub(
            r"\[([^\]]+)\]\(([^)]+)\)", reference_link, description
        )
    if not sequence or sequence[-1] != "Foundation.v":
        raise ValueError("Missing public foundation entry point")
    for idx, path in enumerate(sequence):
        nav = []
        if idx:
            nav.append(
                wiki(
                    source_pages[sequence[idx - 1]].stem,
                    "← " + Path(sequence[idx - 1]).stem,
                )
            )
        if idx + 1 < len(sequence):
            nav.append(
                wiki(
                    source_pages[sequence[idx + 1]].stem,
                    Path(sequence[idx + 1]).stem + " →",
                )
            )
        src = source_pages[path].stem + ".md"
        docs[src] = docs[src].replace(
            " · [Source file]", " · " + " · ".join(nav) + " · [Source file]", 1
        )
    index_doc = [
        HEADER + "# HoTTM mathematical reference",
        f"Reading copy of [{ref.rev[:12]}]({BASE}/commit/{ref.rev}). HoTTM, including its foundation, is in active development. The number theory and general topology developments are experimental.",
        " · ".join(
            wiki(k, k)
            for k in [
                "Declarations",
                "Renamed declarations",
                "Diagrams",
                "Mathematical context",
                "Changes",
                "Reading and annotations",
            ]
        ),
        "## Cumulative foundation",
        "\n".join(
            f"{i}. " + source_note(path) + " — " + introduction[path]
            for i, path in enumerate(sequence, 1)
        ),
    ]
    pool = set(source_pages) - set(sequence)

    def section(title, paths):
        selected = [p for p in paths if p in pool]
        pool.difference_update(selected)
        if selected:
            index_doc.extend(
                ["## " + title, "\n".join("- " + source_note(p) for p in selected)]
            )

    section(
        "Arithmetic and algebra",
        ["Mathematics/Arithmetic.v", "Mathematics/Decisions.v", "Mathematics/FiniteTypes.v",
         "Mathematics/BinaryWords.v"]
        + sorted(p for p in pool if p.startswith(("Mathematics/Arithmetic/", "Mathematics/Algebra/",
                                                "Mathematics/NumberTheory/"))),
    )
    section(
        "General topology",
        ["Mathematics/GeneralTopology.v"]
        + sorted(p for p in pool if p.startswith("Mathematics/Topology/")),
    )
    section(
        "Category theory",
        ["Mathematics/CategoryTheory.v"]
        + sorted(p for p in pool if p.startswith("Mathematics/CategoryTheory/")),
    )
    section(
        "Further mathematics", sorted(p for p in pool if p.startswith("Mathematics/"))
    )
    section(
        "Infrastructure and public interfaces",
        sorted(p for p in pool if (p.startswith("Infra/") and not p.startswith("Infra/Transfer/")) or "/" not in p),
    )
    section(
        "Trocq mathematical backend",
        sorted(
            p
            for p in pool
            if p.startswith("Infra/Transfer/")
        ),
    )
    section(
        "Examples",
        sorted(
            p
            for p in pool
            if p.startswith(("docs/examples/", "Tests/Trocq/Examples/", "vendor/trocq/examples/"))
        ),
    )
    section("Regression and integration libraries", sorted(pool))
    index_doc.extend(
        [
            "## Historical examples",
            "\n".join("- " + source_note(p) for p in sorted(external)),
        ]
    )
    docs["Index.md"] = "\n\n".join(index_doc) + "\n"
    read = (
        HEADER
        + "# Reading and annotations\n\nUse Reading view for proportional declarations. Each **Source** link opens the generating command at the recorded Git revision. Each **Annotate** link opens a personal Markdown note; the first click creates it. You can use ordinary Obsidian links, LaTeX, embeds, and editable TikZ blocks there.\n\nThe handwritten command appears in source order. **Computation rules** gives open-variable, kernel-checked judgmental clauses with ↦ and linked propositional laws with =. Braces and brackets record implicit arguments. Clauses whose inputs, result and hypotheses exceed 100 printed characters have an omission note linking to the law or defining source. Collections of more than four short clauses fold after the first two. Follow the symbol links below a collection to its declarations.\n\nExpand **Exported type** to see section parameters, implicit binders and the compiled universe context. **Elaborated body** shows a transparent definition constructed in proof mode as a Rocq term. Theorems have statements only. Generated fields, predicates, constructors and rules have their own anchors. A test file can contain only checks or anonymous goals.\n\nThe source and generated terms use Rocq’s reference information. Bound variables and punctuation can remain plain text. An ambiguous target remains plain. "
        + wiki("Link resolution", "Unresolved source references")
        + ".\n\nUpdate from the project checkout with \x60nix develop --command python3 tools/mathematical-reference/generate.py --vault /path/to/vault\x60. An explicit \x60--rename OLD=NEW\x60 attaches an existing annotation to a renamed declaration. The generator checks generated pages for personal edits before updating and never writes inside the annotation directory. "
        + wiki("Changes", "Review changes")
        + ".\n"
    )
    docs["Reading and annotations.md"] = read
    docs["Link resolution.md"] = (
        HEADER
        + "# Link resolution\n\n"
        + (
            "Rocq recorded these references without sufficient namespace information to select one target. They remain plain in the source text.\n\n"
            + "\n".join(
                f"- [{p}, line {line}]({source_url(ref.rev, p, line)}) · {escaped(name)}"
                for p, line, name in sorted(ref.unresolved)
            )
            if ref.unresolved
            else "All source references with an indexed mathematical target were resolved."
        )
        + "\n"
    )
    for alias, original in aliases.items():
        docs[str(Path(alias).with_suffix(".md"))] = (
            HEADER
            + "# "
            + Path(alias).name
            + "\n\n"
            + source_note(original)
            + " · [Source symlink]("
            + source_url(ref.rev, alias)
            + ")\n"
        )
    docs["Source aliases.md"] = (
        HEADER
        + "# Source aliases\n\nTracked source symlinks share their target’s reference page.\n\n"
        + "\n".join(
            "- " + escaped(a) + " → " + source_note(b)
            for a, b in sorted(aliases.items())
        )
        + "\n"
    )
    docs["Index.md"] += "\n" + wiki("Source aliases", "Source symlinks") + "\n"
    return docs, change_doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vault", type=Path, required=True)
    parser.add_argument(
        "--directory", default="HoTTM Reference", help="directory relative to the vault"
    )
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--rename", action="append", default=[], metavar="OLD=NEW")
    parser.add_argument(
        "--install-css",
        action="store_true",
        help="install and enable the scoped Obsidian snippet",
    )
    args = parser.parse_args()
    vault = args.vault.expanduser().resolve()
    if not (vault / ".obsidian").is_dir():
        parser.error("Choose an existing Obsidian vault.")
    root = safe_path(vault, args.directory)
    if root == vault or any(
        part.startswith(".") or any(c in part for c in "#^[]|")
        for part in Path(args.directory).parts
    ):
        parser.error("Choose a dedicated reference directory within the vault.")
    if not 1 <= args.jobs <= 32:
        parser.error("--jobs must be between 1 and 32")
    rev = run(["git", "rev-parse", "HEAD"]).decode().strip()
    # Source links must describe the actual input, including the foundation index.
    if run(
        [
            "git",
            "status",
            "--porcelain",
            "--untracked-files=all",
            "--",
            "*.v",
            "Foundation/Dependencies.md",
        ]
    ):
        parser.error(
            "Commit the mathematical sources and dependency sequence before generating pinned references."
        )
    index, aliases = sources()
    run(["make", "all"])
    renames = dict(item.split("=", 1) for item in args.rename)
    files = inventory(index, args.jobs)
    ref = Reference(load_pages(files), root.relative_to(vault).as_posix(), rev)
    root.mkdir(parents=True, exist_ok=True)
    with safe_path(root, ".hottm-reference.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        write_reference(ref, root, vault, index, aliases, renames, args.install_css)


def current_name(name, table):
    visited = set()
    while name in table:
        if name in visited:
            raise ValueError(f"Cyclic declaration migration for {name}")
        visited.add(name)
        name = table[name]
    return name


def migrated_names(previous, declarations, table, explicit, aliases=()):
    """Follow recorded renames. Keep each ambiguous annotation at its own address."""
    former = previous.get("decls", {}).keys() | previous.get("retired", {}).keys()
    candidates = defaultdict(list)
    for old in former - declarations.keys() - explicit.keys():
        new = current_name(old, table)
        if new in declarations and new not in former:
            candidates[new].append(old)
    claimed = set(explicit.values())
    matched = {}
    for new, owners in candidates.items():
        primary = [old for old in owners if old not in aliases] or owners
        if len(primary) == 1 and new not in claimed:
            matched[primary[0]] = new
    return matched | explicit


def write_reference(ref, root, vault, index, aliases, renames, install_css):
    previous = json.loads((root / STATE).read_text()) if (root / STATE).exists() else {}
    rev = ref.rev
    with (ROOT / "docs" / "declaration-renames.tsv").open() as table:
        rows = list(csv.DictReader(table, delimiter="\t"))
    changes = {r["former"]: r["current"] for r in rows}
    retired_aliases = {
        r["former"]
        for r in rows
        if r["change"] in {"retired abbreviation", "retired module alias"}
    }
    associations = migrated_names(
        previous, ref.decls, changes, renames, retired_aliases
    )
    records, retired, changed, moved, added = install_ids(
        ref.decls, previous, associations
    )
    docs, changelog = notes(
        ref, records, retired, changed, moved, added, previous, index, aliases, changes
    )
    migration_index = []
    for old in sorted(changes):
        new = current_name(old, changes)
        if new in ref.decls:
            migration_index.append(
                "- " + escaped(old) + " → " + ref.link(ref.decls[new], escaped(new))
            )
    docs["Renamed declarations.md"] = (
        HEADER + "# Renamed declarations\n\n" + "\n".join(migration_index) + "\n"
    )
    # A handwritten link may point to an older page. Retain that block address
    # even after a move, a second move, or removal of the declaration.
    former = previous.get("addresses", {}).copy()
    current = {d.ident: d for d in ref.decls.values()}
    for name, r in {**retired, **previous.get("decls", {})}.items():
        if r["id"] not in current or current[r["id"]].page != r["page"]:
            former[r["page"] + "#^" + r["id"]] = {
                "name": name,
                "annotation": r["annotation"],
            }
    for address, old in sorted(
        former.items(), key=lambda item: (item[1]["name"], item[0])
    ):
        page, anchor = address.split("#^")
        d = current.get(anchor)
        if d and d.page == page:
            del former[address]
            continue
        destination = page + ".md"
        if destination not in docs:
            docs[destination] = HEADER + "# " + Path(page).name + "\n"
        links = [ref.wiki(old["annotation"], "Retained annotation")]
        target = d or ref.decls.get(current_name(old["name"], changes))
        if target:
            links.insert(0, ref.link(target, escaped(target.name)))
        link = " · ".join(links)
        docs[destination] += (
            "\n" + escaped(old["name"]) + " → " + link + " ^" + anchor + "\n"
        )
    state = {
        "schema": 1,
        "revision": rev,
        "decls": records,
        "retired": retired,
        "changes": changelog,
        "addresses": former,
    }
    if "css" in previous:
        state["css"] = previous["css"]
    css = vault / ".obsidian/snippets/hottm-math-reference.css"
    if install_css:
        content = (HERE / css.name).read_bytes()
        if (
            css.exists()
            and css.read_bytes() != content
            and previous.get("css") != hashlib.sha256(css.read_bytes()).hexdigest()
        ):
            raise ValueError("The existing snippet has been edited: " + str(css))
        state["css"] = hashlib.sha256(content).hexdigest()
    count = publish(root, docs, state, previous)
    safe_path(root, "Annotations").mkdir(exist_ok=True)
    if install_css:
        if not css.exists() or css.read_bytes() != content:
            replace(css, content)
        appearance = vault / ".obsidian/appearance.json"
        settings = json.loads(appearance.read_text()) if appearance.exists() else {}
        if css.stem not in settings.setdefault("enabledCssSnippets", []):
            settings["enabledCssSnippets"].append(css.stem)
            replace(
                appearance,
                (json.dumps(settings, ensure_ascii=False, indent=2) + "\n").encode(),
            )
    print(
        f"{len(ref.pages)} compiled source files, {len(records)} declaration anchors, "
        f"{len(docs)} generated pages, {count} pages updated. {root / 'Index.md'}"
    )


if __name__ == "__main__":
    main()
