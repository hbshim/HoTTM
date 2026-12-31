"""Build the optional Ltac2 sharing helper in a new, isolated directory."""
import argparse
from pathlib import Path
import subprocess

from native import build_plugin, environment, native_paths

HERE = Path(__file__).resolve().parent


def compile_source(work, build, src, roots):
    flags = [*native_paths(), "-R", build, "HoTTM", "-Q", work, ""]
    result = subprocess.run(["rocq", "compile", "-q", "-noinit", *flags, src], cwd=work,
                            env=environment(work, roots), text=True, stdout=subprocess.PIPE, check=True)
    return result.stdout


def prepare(work, build):
    build_plugin(work, "hottm-share", HERE / "share.ml")
    (work / "Share.v").write_bytes((HERE / "Share.v.in").read_bytes())
    compile_source(work, build, "Share.v", ())


if __name__ == "__main__":
    import os
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    folder = parser.parse_args().directory.resolve()
    folder.mkdir()
    prepare(folder, Path(os.environ["DUNE_BUILD_DIR"]) / "default")
