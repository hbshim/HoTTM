"""Extract each mathematical chapter into a fresh client after building its imports."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
prefix = Path(os.environ["TROCQ_PREFIX"])
with tempfile.TemporaryDirectory(prefix="number-systems-") as raw:
    for path in [HERE.parent / "arithmetic.md", HERE.parent / "number-systems.md", *sorted(HERE.glob("*.md"))]:
        blocks = re.findall(r"^```(?:rocq|coq)[ \t]*\n(.*?)^```[ \t]*$", path.read_text(), re.M | re.S)
        if os.getenv("READER_ONLY") and path.stem not in os.getenv("READER_ONLY").split(","):
            continue
        if not blocks:
            continue
        client = Path(raw) / ("Reader" + path.stem.replace("-", "") + ".v")
        client.write_text("\n".join(blocks))
        print(path.name, len(blocks), hashlib.sha256(client.read_bytes()).hexdigest(), flush=True)
        subprocess.run(["rocq", "compile", "-q", "-boot", "-noinit", "-R", str(build), "HoTTM",
                        "-R", str(prefix / "Ltac2"), "Ltac2",
                        "-R", str(prefix / "Trocq"), "Trocq", str(client)],
                       check=True, cwd=ROOT)
