"""Check term notation in maintained Rocq sources, examples and compiler output."""

import ast
import os
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[2]
DEFAULT_SCOPES = {"core_scope", "function_scope", "type_scope"}
FENCE = re.compile(r"^\s*```(?:rocq|coq|rocq-prover)[ \t]*\n(.*?)^\s*```[ \t]*$", re.M | re.S)
# Keep strings atomic, including doubled quotes. A qualified name, projection
# or recursive notation's '..' must not end a command.
TOKEN = re.compile(r'''\(\*|\*\)|"(?:[^"]|"")*"|[\w']+|:=|\.{2,}|\.(?!\s|\(\*|$)\w*|\S''')


def tokens(text):
    depth = 0
    for token in TOKEN.finditer(text):
        word = token.group()
        if word == "(*":
            depth += 1
        elif depth:
            depth -= word == "*)"
        else:
            yield token


def interpretations(text):
    """Yield line, spelling and scope. Field clauses can end before a period."""
    parts = list(tokens(text))
    words = [part.group() for part in parts]
    for i, word in enumerate(words):
        if word not in {"Notation", "Infix", "where", "and"}:
            continue
        previous = words[i - 1] if i else ""
        if previous in {"Reserved", "Ltac2", "Tactic"}:
            continue
        field = word in {"where", "and"}
        if word == "Notation" and previous in {"Number", "String"}:
            label = previous + " Notation"
        elif i + 1 < len(words) and words[i + 1].startswith('"'):
            if field and words[i + 2:i + 3] != [":="]:
                continue
            label = word + " " + words[i + 1]
        else:
            # Notation ident [args] := ... is a syntactic definition.
            continue
        depth = 0
        j = i + 1
        while j < len(words):
            w = words[j]
            next_clause = w == "and" and j + 1 < len(words) and words[j + 1].startswith('"')
            if not depth and (w == "." or field and (w == ";" or next_clause)):
                break
            if w in ("(", "[", "{"):
                depth += 1
            elif w in (")", "]", "}"):
                depth -= 1
            j += 1
        scope = words[j - 1] if j > i + 2 and words[j - 2] == ":" else None
        yield text.count("\n", 0, parts[i].start()) + 1, label, scope


def exported_openings(text):
    if "Open" not in text:
        return
    parts = list(tokens(text))
    words = [part.group() for part in parts]
    for i, word in enumerate(words):
        if word != "Open" or words[i + 1:i + 2] != ["Scope"] or i + 2 >= len(words):
            continue
        if (i and words[i - 1] == "Local") or words[max(i - 4, 0):i] == ["#", "[", "local", "]"]:
            continue
        yield text.count("\n", 0, parts[i].start()) + 1, words[i + 2]


def units(root):
    for base, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if not d.startswith((".", "_build"))
                   and d not in {"vendor", "bak"}]
        for name in files:
            path = Path(base) / name
            if name.startswith((".", "#")) or path.is_symlink():
                continue
            if path.suffix == ".v":
                yield path, 0, path.read_text()
            elif path.suffix == ".md":
                text = path.read_text()
                for block in FENCE.finditer(text):
                    yield path, text.count("\n", 0, block.start(1)), block[1]
            elif path.suffix == ".py" and path.resolve() != Path(__file__).resolve():
                # Include literal Rocq fixtures in test generators. Dynamically
                # assembled commands are covered when compiled with a .glob.
                for node in ast.walk(ast.parse(path.read_text(), filename=str(path))):
                    if isinstance(node, ast.Constant) and isinstance(node.value, str):
                        if re.search(r'\b(?:Notation|Infix|where|Open\s+Scope)\b', node.value):
                            yield path, node.lineno - 1, node.value


def check(root, build=None):
    errors = []
    count = 0
    for path, offset, source in units(root):
        for line, label, scope in interpretations(source):
            count += 1
            if not scope:
                errors.append(f"{path.relative_to(root)}:{offset + line}: unscoped {label}")
        for line, scope in exported_openings(source):
            if scope not in DEFAULT_SCOPES:
                errors.append(f"{path.relative_to(root)}:{offset + line}: nonlocal opening of {scope}")
    if not count:
        raise ValueError("No Rocq notation found")
    # The compiler also records generated declarations and resolved uses.
    # Temporary field interpretations and Number Notation need the source pass.
    if build:
        for path in build.rglob("*.glob"):
            with path.open() as stream:
                next(stream, None)
                if not next(stream, "").startswith(("FHoTTM.", "FHoTTMNamespaceTests.")):
                    continue
                for line in stream:
                    if re.match(r"^(?:not \S+|R\d+:\d+ HoTTM(?:NamespaceTests)?\.\S+) \S+ :::", line):
                        errors.append(f"{path.relative_to(build)}: unscoped notation {line.strip()}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"Verified {count} scoped interpretations in Rocq sources, fixtures and documentation.")


def self_test():
    fixture = '''
(* (* Local Infix "bad" := ignored. *) *)
Reserved Notation "a ⋆ b" (at level 50).
Local Open Scope a_scope. #[local] Open Scope b_scope. Open Scope c_scope.
Notation alias x := (M.x x).
Ltac2 Notation "run" := ().
Local Notation "a ⋆ b" := (M.op a b)
  (only parsing, format "a ⋆ b") : example_scope.
#[local] Infix "+" := M.add.
Number Notation T M.read M.write : numeral_scope.
String Notation T M.read M.write.
Prod Inductive S := op : T where "foo" := op : field_scope
                              and "bar" := (op : T);
  witness : T.
Notation "a ; b" := (pair a b) (only printing).
'''
    got = [scope for _, _, scope in interpretations(fixture)]
    if got != ["example_scope", None, "numeral_scope", None, "field_scope", None, None]:
        raise ValueError(f"Notation scanner regression: {got}")
    if [scope for _, scope in exported_openings(fixture)] != ["c_scope"]:
        raise ValueError("Scope opening scanner regression")


if __name__ == "__main__":
    self_test()
    directory = os.environ.get("DUNE_BUILD_DIR")
    check(ROOT, Path(directory) / "default" if directory else None)
