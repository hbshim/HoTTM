"""Extract executable Rocq blocks, or check the manual against its companion."""

import argparse
import difflib
from pathlib import Path
import re
import sys


TERMINOLOGY_HEADER = "| Type-theoretic terminology | Categorical or mathematical terminology |"


def terminology_table(text: str) -> str:
    for paragraph in text.strip().split("\n\n"):
        if paragraph.startswith(TERMINOLOGY_HEADER + "\n"):
            return paragraph + "\n"
    return ""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manual", type=Path)
    parser.add_argument("companion", nargs="?", type=Path)
    args = parser.parse_args()
    manual, companion = args.manual, args.companion
    text = manual.read_text(encoding="utf-8")
    blocks = re.findall(
        r"^```(?:rocq|coq)\n(.*?)^```$", text, re.MULTILINE | re.DOTALL
    )
    if not blocks:
        sys.stderr.write(f"No Rocq blocks in {manual}\n")
        return 1
    displayed = "\n\n".join(block.rstrip("\n") for block in blocks) + "\n"
    if companion is None:
        sys.stdout.write(displayed)
        return 0
    dictionary = manual.with_name("terminology.md")
    source = companion.read_text(encoding="utf-8")
    dictionary_text = dictionary.read_text(encoding="utf-8")
    table = terminology_table(dictionary_text)
    rows = [line for line in dictionary_text.splitlines() if line.strip() and not line.startswith("# ")]
    if not table or rows != table.splitlines() or any(row.count("|") != 3 for row in rows):
        sys.stderr.write(f"Expected a single two-column terminology table in {dictionary}\n")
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
