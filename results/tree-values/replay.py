"""Replay the tree game proofs from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
MODULES = ("Counting", "Game", "Front", "Saturation", "Quiet",
           "Trees", "Arms", "Labels", "Triangular", "Pair",
           "Hinge", "Puzzle", "Centers", "Short", "Packing",
           "Symmetry", "Lower", "Witness", "Small", "Groups",
           "Exposure", "Select", "Strict", "Replies", "Branches",
           "Cases", "Density", "Floor", "Weights", "Splits",
           "Scores", "Reduce", "Certify", "Initial", "Sharp",
           "Audit")
AUDIT = {"Graph.rule", "Graph.loss", "Graph.opening", "Graph.first",
         "Graph.free_bound", "Graph.hit", "Graph.full", "Graph.quiet",
         "Graph.one_choice", "Double.outcome", "Double.small", "Trees.simple",
         "Trees.radius", "Trees.forest", "Trees.center", "Trees.opening_branch",
         "Trees.opening_direct", "Trees.opening_tip", "Trees.menu", "Trees.prescribed",
         "Trees.library", "Trees.unique_branch", "Trees.triangular", "Trees.realization",
         "Trees.twins", "Trees.lower_bound", "Pair.balance", "Trees.left_inverse",
         "Trees.right_inverse", "Trees.unchanged", "Trees.changed", "Trees.same_size",
         "Trees.west_value", "Trees.misses", "Trees.puzzle", "Trees.counted",
         "Trees.standard", "Trees.twenty", "Trees.million", "Graph.exact_free",
         "Trees.limits", "Trees.narrow", "Trees.formula", "Trees.exact_shape",
         "Six.verified", "Trees.small_score", "Trees.middle_value", "Trees.sharp",
         "Trees.attained", "Trees.large_staircase"}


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
            r"'StoneValues\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a false puzzle count")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="tree-values-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in MODULES:
            src = HERE / "lean" / (mod + ".lean")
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

        for module in MODULES:
            build(module)

        if args.negative:
            path = work / "Puzzle.lean"
            source = path.read_text(encoding="utf-8")
            if source.count("choices 3 4=20") != 1:
                raise ValueError("Puzzle statement missing")
            path.write_text(source.replace("choices 3 4=20", "choices 3 4=19"), encoding="utf-8")
            bad = run("Puzzle")
            if not (bad.returncode and "mismatch" in bad.stdout and "19" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected the false puzzle count to fail")
            print("The altered board count was rejected.")
    print("All tree-value proofs passed.")


if __name__ == "__main__":
    main()
