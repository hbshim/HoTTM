"""Compare the resident guard with fresh invocations in a disposable checkout."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from filelock import FileLock


def check(root):
    checkout, products = root / "checkout", root / "products"
    tools = checkout / "tools"
    tools.mkdir(parents=True)
    script = tools / "live-build.py"
    shutil.copy2(Path(__file__).resolve().parents[2] / "tools/live-build.py", script)
    env = dict(os.environ, HOTTM_BUILD_ROOT=str(products),
               TROCQ_BUILD_ROCQPATH=str(root / "external"),
               PATH=str(tools) + os.pathsep + os.environ["PATH"])
    command = [sys.executable, "-B", str(script)]
    serial = 0
    with subprocess.Popen(command + ["--editor-server"], cwd=checkout, env=env,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        def request():
            nonlocal serial
            serial += 1
            proc.stdin.write(f"{serial}\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            assert line.startswith(f"{serial} "), line
            return line.split()[1:]

        def sample():
            fresh = subprocess.check_output(command + ["--editor-status"], cwd=checkout,
                                            env=env, text=True).split()
            assert len(fresh) == 2 and fresh == request()
            return fresh

        try:
            original = sample()
            with FileLock(products / "_build-trocq/live.lock"):
                assert request() == ["busy"]
            assert sample() == original
            source = checkout / "Test.v"
            source.write_text("Check Type.")
            edited = sample()
            assert edited[0] != original[0] and edited[1] == original[1]
            for path in (source, products / "_build-local/default/Test.vo",
                         products / "_build-local/install/Plugin.cmxs", tools / "rocq"):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("version-a")
                path.chmod(0o755)
                before = sample()
                stamp = path.stat().st_mtime_ns
                new = path.with_suffix(".tmp")
                new.write_text("version-b")
                new.chmod(0o755)
                os.utime(new, ns=(stamp, stamp))
                new.replace(path)
                assert sample()[0 if path == source else 1] != before[0 if path == source else 1]
            script.write_text(script.read_text() + "\n# revised\n")
            proc.stdin.write("1000\n")
            proc.stdin.flush()
            assert proc.wait(timeout=5) != 0 and not proc.stdout.read()
        finally:
            if proc.poll() is None:
                proc.kill()
    print("Guard matched fresh checks, rejected a locked sample and detected replacements.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
