"""Typeset kernel-checked computation clauses in the declaration's mathematical context."""

from dataclasses import dataclass, replace
import re


# Layout of Rocq's annotated term printer, without interpreting expressions.
GLOBAL = re.compile(r"\x1e([^\x1f]+)\x1f([^\x1d]*)\x1d")
TOKENS = re.compile(r"\s+|:=|=>|->|<->|⁻¹|[^\W\d][\w']*|[0-9]+|.", re.DOTALL)
SYMBOL = {
    "→": r"\to ", "->": r"\to ", "⇒": r"\Rightarrow ", "↦": r"\mapsto ",
    "=>": r"\mapsto ", "λ": r"\lambda ", "fun": r"\lambda ",
    "∏": r"\prod ", "∀": r"\forall ", "forall": r"\forall ", "∑": r"\sum ",
    "∃": r"\exists ", "×": r"\times ", "∘": r"\circ ", "∼": r"\sim ",
    "≃": r"\simeq ", "↔": r"\leftrightarrow ", "·": r"\mathbin{\cdot} ",
    "¬": r"\neg ", "≤": r"\leq ", "≥": r"\geq ", "⁻¹": r"^{-1}",
    ":=": r"\mathrel{:=}", "%": r"\%", "{": r"\{", "}": r"\}", "#": r"\#",
    "&": r"\&", "$": r"\$", "\\": r"\backslash ", "^": r"\mathbin{\text{ˆ}}",
}
BUILTINS = {"Type", "SProp", "Prop", "Set"}
NUMERALS = {"HoTTM.Foundation.BasicTypes.Nat.zero": "0", "HoTTM.Foundation.BasicTypes.Nat.succ": "succ"}
INLINE_LIMIT = 100


def identifier(value):
    return value.replace("_", r"\_")


def math(text):
    def plain(part):
        items = []
        for token in TOKENS.findall(part):
            if token.isspace():
                items.append(r"\,")
            elif token in SYMBOL:
                items.append(SYMBOL[token])
            elif token in BUILTINS:
                items.append(r"\mathsf{" + token + "}")
            elif len(token) > 1 and token[0].isalpha():
                items.append(r"\mathit{" + identifier(token) + "}")
            else:
                items.append(identifier(token))
        return "".join(items)

    parts = []
    start = 0
    for m in GLOBAL.finditer(text):
        parts.append(plain(text[start : m.start()]))
        if m[1] == "HoTTM.Foundation.BasicTypes.Nat.zero":
            parts.append("0")
        else:
            shown = NUMERALS.get(m[1], m[2])
            parts.append(r"\mathsf{" + identifier(shown) + "}")
        start = m.end()
    parts.append(plain(text[start:]))
    return "".join(parts)


@dataclass(frozen=True)
class Rule:
    owner: str
    law: str
    kind: str
    lhs: str
    rhs: str
    family: str
    locals: frozenset
    arguments: tuple
    hypotheses: tuple = ()

    @classmethod
    def from_row(cls, row):
        _, owner, law, kind, lhs, rhs, family, names, *tail = row
        if kind not in {"judgmental", "propositional"} or len(tail) % 2:
            raise ValueError(f"Malformed computation clause for {owner}")
        return cls(owner, law, kind, lhs, rhs, family, frozenset(names.split()), tuple(zip(tail[::2], tail[1::2])))

    def display_key(self):
        """Identify clauses whose printed terms differ only in the names of rigid locals."""
        variables = {}

        def tokens(text):
            result = []
            start = 0
            for m in GLOBAL.finditer(text):
                result.extend(local_tokens(text[start:m.start()]))
                result.append(("global", m[1]))
                start = m.end()
            result.extend(local_tokens(text[start:]))
            return tuple(result)

        def local_tokens(text):
            for token in TOKENS.findall(text):
                if token in self.locals:
                    yield ("local", variables.setdefault(token, len(variables)))
                elif not token.isspace():
                    yield token

        inputs = self.arguments if self.kind == "judgmental" and self.arguments else [("term", self.lhs)]
        return tuple((mode, tokens(term)) for mode, term in inputs), tokens(self.rhs), tuple(map(tokens, self.hypotheses))

    def displayed_terms(self):
        inputs = [term for _, term in self.arguments] if self.kind == "judgmental" and self.arguments else [self.lhs]
        return [*inputs, self.rhs, *self.hypotheses]

    def fits_inline(self):
        printed = GLOBAL.sub(lambda m: NUMERALS.get(m[1], m[2]), " ".join(self.displayed_terms()))
        return len(" ".join(printed.split())) <= INLINE_LIMIT

    def formula(self):
        rhs = math(self.rhs)
        if self.kind == "propositional":
            return "$" + math(self.lhs) + " = " + rhs + "$"
        groups = []
        for style, term in self.arguments:
            if style.endswith("+") and groups:
                groups[-1][1].append(math(term))
            else:
                groups.append((style, [math(term)]))
        parts = []
        for style, group in groups:
            clause = r",\, ".join(group) + r" \mapsto"
            if style == "brace":
                clause = r"\{" + clause + r"\}"
            elif style == "bracket":
                clause = "[" + clause + "]"
            parts.append(clause)
        if not parts:
            parts.append(math(self.lhs) + r" \mapsto")
        return "$" + r"\; ".join(parts) + " " + rhs + "$"


def index_rules(pages, declarations):
    """Attach each rule to its operation and its eliminator's verified input type."""
    by_owner = {}
    groups = {name: shape for page in pages for name, shape in page.binder_groups.items()}
    eliminators = {}
    for page in pages:
        for r in page.rules:
            if r.owner not in declarations:
                continue
            if r.law and r.law not in declarations:
                raise ValueError("Unindexed computation law " + r.law)
            if r.arguments and (shape := groups.get(r.owner)):
                args = []
                for i, (style, term) in enumerate(r.arguments):
                    mode = style.rstrip("+")
                    if i < len(shape) and shape[i] != "?":
                        join = shape[i] == "+" and i > 0 and args[-1][0].rstrip("+") == mode
                        style = mode + ("+" if join else "")
                    args.append((style, term))
                r = replace(r, arguments=tuple(args))
            if r.law in page.rule_hypotheses:
                r = replace(r, hypotheses=page.rule_hypotheses[r.law])
            by_owner.setdefault(r.owner, []).append(r)
            # The dependent eliminator is the canonical display on an inductive.
            if r.family in declarations and (
                r.owner == r.family + "_rect" or (r.law and r.owner.endswith(".rect"))
            ):
                eliminators[r.family] = r.owner
    return by_owner, eliminators


def section(owner, by_owner, eliminators, link, source):
    lines = []
    for name in dict.fromkeys((owner, eliminators.get(owner))):
        if not name or name not in by_owner:
            continue
        if name != owner:
            lines.append(link(name))
        symbols = {}
        for kind, title in (("judgmental", "Judgmental"), ("propositional", "Propositional")):
            clauses = {}
            for rule in by_owner[name]:
                if rule.kind != kind:
                    continue
                key = rule.display_key()
                current = clauses.get(key)
                if current is None or (rule.law and (not current.law or
                        rule.law.rpartition(".")[0] == name.rpartition(".")[0])):
                    clauses[key] = rule
            if not clauses:
                continue
            lines.append("**" + title + "**")
            items, omitted = [], []
            for rule in clauses.values():
                if not rule.fits_inline():
                    omitted.append(rule)
                    continue
                for term in rule.displayed_terms():
                    for target, shown in GLOBAL.findall(term):
                        if target != name:
                            symbols.setdefault(target, shown)
                premise = " given " + ", ".join("$" + math(h) + "$" for h in rule.hypotheses) if rule.hypotheses else ""
                witness = " · " + link(rule.law) if rule.law else ""
                items.append("- " + rule.formula() + premise + witness)
            if len(items) > 4:
                lines.append("\n".join(items[:2]))
                lines.append("> [!hottm-computation]- " + str(len(items) - 2)
                             + " further rules\n" + "\n".join("> " + item for item in items[2:]))
            elif items:
                lines.append("\n".join(items))
            if omitted:
                count = len(omitted)
                note = f"{count} longer {'clause' if count == 1 else 'clauses'} omitted"
                addresses = list(dict.fromkeys(link(r.law) if r.law else source(name) for r in omitted))
                if len(addresses) > 3:
                    lines.append("> [!hottm-computation]- " + note + "\n" + "\n".join("> - " + a for a in addresses))
                else:
                    lines.append(note + ". " + " · ".join(addresses))
        # Obsidian's MathJax does not create native declaration links inside a formula.
        links = [dest for target, label in symbols.items() if (dest := link(target, label))]
        if links:
            lines.append(" · ".join(links))
    if not lines:
        return ""
    body = "\n\n".join(lines)
    return "> [!hottm-computation] Computation rules\n" + "\n".join(
        "> " + line if line else ">" for line in body.splitlines()
    ) + "\n"
