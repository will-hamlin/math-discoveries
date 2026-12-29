"""Replay the fixed-tail proof from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SHARED = ("Play", "Lift", "Test", "Data", "Winner",
          "Memory", "Window", "Fixed", "Checks", "Grundy")
LOCAL = ("Packing", "Spending", "Strip", "Value", "Leaves",
         "Budget", "Edges", "StarBounds", "StarShift", "Grid",
         "Five", "Wins", "Middle", "Subsets", "Catalog",
         "Totals", "Audit")
AUDIT = {"low_by_degree", "upper", "lower", "additive", "correct",
         "unique", "every_game", "Leaves.moves", "Leaves.mex", "Leaves.loss",
         "Leaves.fixed_graph", "Leaves.unique_loss", "Star.bottom", "Star.top", "Star.witness",
         "Star.fixed_tails", "Star.five", "Star.invisible", "Star.puzzle", "Star.spokes_win",
         "Star.tail_win", "Star.detach_win", "Star.twelve", "Star.root_works", "Star.middle_works",
         "Star.dip", "Star.least_five", "Star.catalogue", "Star.once", "Star.count_all",
         "Star.only_twelve", "Star.three_sizes", "at_most", "at_least", "omissions",
         "with_bounds", "Leaves.range", "Leaves.all_graphs"}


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
            r"'Spokes\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a false table entry")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="extra-spokes-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for modules, folder in [(SHARED, HERE.parent / "star-kayles"), (LOCAL, HERE)]:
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

        for module in SHARED + LOCAL:
            build(module)

        if args.negative:
            # Replace the correct value at eight spokes and 34 tail edges.
            path = work / "Grid.lean"
            source = path.read_text(encoding="utf-8")
            token = re.search(r"\| 8 => 0x([0-9a-f]+)", source)
            word = int(token.group(1), 16)
            if word >> 204 != 1:
                raise ValueError("Unexpected sample")
            path.write_text(source[:token.start(1)] + format(word ^ (1 << 204), "x") +
                            source[token.end(1):], encoding="utf-8")
            bad = run("Grid")
            if not (bad.returncode and "decide" in bad.stdout and "false" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected the false grid to fail")
            print("The altered value at (8, 34) was rejected.")
    print("All extra-spoke proofs passed.")


if __name__ == "__main__":
    main()
