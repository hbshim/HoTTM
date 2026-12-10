"""Check the manual's compiled examples and its introductory terminology table."""

import difflib
from pathlib import Path
import re
import sys


def terminology_table(text: str) -> str:
    for paragraph in text.split("\n\n"):
        if paragraph.startswith("| Conventional type-theoretic terminology |"):
            return paragraph + "\n"
    return ""


def main() -> int:
    manual, companion = map(Path, sys.argv[1:])
    dictionary = manual.with_name("terminology.md")
    text = manual.read_text(encoding="utf-8")
    blocks = re.findall(
        r"^```rocq\n(.*?)^```$", text, re.MULTILINE | re.DOTALL
    )
    if not blocks:
        sys.stderr.write(f"No Rocq blocks in {manual}\n")
        return 1
    displayed = "\n\n".join(block.rstrip("\n") for block in blocks) + "\n"
    source = companion.read_text(encoding="utf-8")
    table = terminology_table(dictionary.read_text(encoding="utf-8"))
    if not table:
        sys.stderr.write(f"No introductory terminology table in {dictionary}\n")
        return 1
    for origin, expected, actual in (
        (companion, source, displayed),
        (dictionary, table, terminology_table(text)),
    ):
        if actual != expected:
            sys.stderr.writelines(difflib.unified_diff(
                expected.splitlines(keepends=True), actual.splitlines(keepends=True),
                fromfile=str(origin), tofile=str(manual),
            ))
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
