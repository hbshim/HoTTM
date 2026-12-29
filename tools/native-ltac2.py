"""Adapt only private source copies. Preserve the upstream license and logical names."""

import os
from pathlib import Path
import subprocess


def source_directory():
    # The pinned shell supplies ROCQLIB. Its user-contrib/Ltac2 need
    # contain only the sources. The Rocq -where fallback checks for a
    # stock Prelude and is only needed for unconfigured installations.
    root = os.environ.get("ROCQLIB") or subprocess.check_output(
        ["rocq", "c", "-where"], text=True).strip()
    return Path(root).resolve(strict=True) / "user-contrib/Ltac2"


PATCHES = {
    "Init.v": ('Require Corelib.Init.Ltac.', 'Declare ML Module "rocq-runtime.plugins.ltac".'),
    "Notations.v": ('Require Import Corelib.Init.Ltac.',
                    'Require Ltac2.Init. Local Ltac easy_forward_decl := fail "No easy tactic installed".'),
}


def copy_ltac2(src, dst):
    dst.mkdir()
    files = sorted(src.glob("*.v"))
    if len(files) != 38:
        raise ValueError(f"Expected the 38 Rocq 9.1.1 Ltac2 sources in {src}")
    for path in files:
        text = path.read_text()
        if path.name in PATCHES:
            old, new = PATCHES[path.name]
            if text.splitlines()[10] != old or text.count(old) != 1:
                raise ValueError(f"Unexpected upstream bootstrap in {path}")
            text = text.replace(old, new)
        (dst / path.name).write_text(text)
