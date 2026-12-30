"""Replay the protected-opening proofs from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SHARED = ('Counting', 'Game')
BASE = ('Arena',)
LOCAL = ('Wood', 'Stem', 'Regroup', 'Forks', 'Cut', 'Gates', 'Ports', 'Sites', 'Backward', 'Audit')
AUDIT = {'shrinks', 'law', 'zero', 'assoc', 'path_zero', 'halve', 'consecutive', 'parity', 'reset', 'layer1', 'raise', 'cascade', 'layer2', 'layer3', 'advance', 'beside', 'apart', 'widen', 'skip', 'forbidden', 'protected_scores', 'respects', 'digits', 'design', 'all_scores', 'degree', 'incoming', 'low_gate', 'later', 'all_gates'}


def tool_directory(folder):
    if folder:
        return Path(folder).resolve()
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    local = home / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin"
    if local.is_dir():
        return local
    lean = shutil.which("lean")
    if lean:
        return Path(lean).parent
    raise SystemExit("Supply the Lean toolchain's bin directory with --bin")


def audit(module, output):
    if "sorryAx" in output or "declaration uses `sorry`" in output:
        raise ValueError(f"Unproved declaration in {module}")
    if module == "Audit":
        reports = re.findall(
            r"'StoneValues\.Thin\.Wide\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            output,
        )
        for theorem, axioms in reports:
            extra = {x.strip() for x in axioms.split(",") if x.strip()} - {
                "propext", "Classical.choice", "Quot.sound"}
            if extra:
                raise ValueError(f"Unexpected axioms on {theorem}: {extra}")
        if missing := AUDIT - {name for name, _ in reports}:
            raise ValueError(f"Missing reports on {missing}")
        print(output, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    cli.add_argument("--recheck", action="store_true", help="add leanchecker replay")
    cli.add_argument("--negative", action="store_true", help="require rejection of a false interval claim")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="wide-trees-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for modules, folder in [(SHARED, HERE.parent / "tree-values"), (BASE, HERE.parent / "thin-trees"), (LOCAL, HERE)]:
            for mod in modules:
                src = folder / "lean" / (mod + ".lean")
                shutil.copyfile(src, work / src.name)
        env = {**os.environ, "LEAN_PATH": str(work), "LEAN_NUM_THREADS": "2"}
        command = [str(lean), "-j2", "-M6200", "-s65536", "-DElab.async=false"]

        def run(name):
            return subprocess.run(
                command + ["-o", name + ".olean", name + ".lean"], cwd=work, env=env,
                check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", errors="replace",
            )

        def build(module):
            print("Checking", module, flush=True)
            r = run(module)
            if r.returncode:
                print(r.stdout[-2500:])
                r.check_returncode()
            audit(module, r.stdout)
            if args.recheck:
                subprocess.run([str(checker), "--verbose", module],
                               cwd=work, env=env, check=True)
            print("Verified", module, flush=True)

        for module in SHARED + BASE + LOCAL:
            build(module)

        if args.negative:
            path = work / "Gates.lean"
            source = path.read_text(encoding="utf-8")
            needle = "if i=0 ∨ i=3 then"
            if source.count(needle) != 1:
                raise ValueError("Missing branch selector")
            path.write_text(source.replace(needle, "if i=0 ∨ i=2 then"), encoding="utf-8")
            bad = run("Gates")
            if not (bad.returncode and "omega could not prove" in bad.stdout):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected swapped forks to fail")
            print("Lean rejected the swapped forks.")
    print("All protected-opening proofs passed.")


if __name__ == "__main__":
    main()
