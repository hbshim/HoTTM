"""Check that the manual's Rocq fences reproduce the compiled companion."""

import difflib
from pathlib import Path
import re
import sys


def main() -> int:
    manual, companion = map(Path, sys.argv[1:])
    blocks = re.findall(
        r"^```rocq\n(.*?)^```$", manual.read_text(encoding="utf-8"), re.MULTILINE | re.DOTALL
    )
    if not blocks:
        sys.stderr.write(f"No Rocq blocks in {manual}\n")
        return 1
    displayed = "\n\n".join(block.rstrip("\n") for block in blocks) + "\n"
    source = companion.read_text(encoding="utf-8")
    if displayed == source:
        return 0
    sys.stderr.writelines(difflib.unified_diff(
        source.splitlines(keepends=True), displayed.splitlines(keepends=True),
        fromfile=str(companion), tofile=str(manual),
    ))
    return 1


if __name__ == "__main__":
    sys.exit(main())
