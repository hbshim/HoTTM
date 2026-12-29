"""Use the same logical roots as Dune in standalone integration probes."""
import os
from pathlib import Path


def native_paths():
    root = Path(os.environ["TROCQ_PREFIX"]).resolve(strict=True)
    return ["-boot", "-R", root / "Ltac2", "Ltac2", "-R", root / "Trocq", "Trocq"]
