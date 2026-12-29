"""Build the ring theorems in a temporary directory, using Lean 4.33.1 and Std."""

import argparse
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SHARED = ("Seats", "TreeGame")
GENERAL = SHARED + ("Pairs", "Reverse", "Seed", "Gap", "Cut", "Extend", "Reduction",
                    "Solution", "Cycle", "Bound", "Uniform")
COMPUTE = ("Axes", "Closure", "Words", "Masks", "Core", "Tape", "Least")
TAIL = ("Return", "Audit")
PUZZLE = ("SevenRooms", "Replies")
DIRECT = ("Small", "Residues")
BRANCHES = (("Seven",), ("Eight",), ("Trace9", "Nine"), ("Trace10", "Ten"))
STANDARD = "[propext, Classical.choice, Quot.sound]"
REPORT = {
    "Audit": ("last_move_wins", "all_positions", "solution", "opening", "any_start",
              "recover", "pure_period", "capacity", "suffix", "cycle_law"),
    "SevenRooms": ("Puzzle.puzzle",),
    "Replies": ("Puzzle.census",),
    "Small": tuple(f"Packed.least{j}" for j in range(1, 7)),
    "Residues": ("Packed.residues4", "Packed.residues5"),
    "Seven": ("Packed.least7",),
    "Eight": ("Packed.least8",),
    "Nine": ("Packed.least9",),
    "Ten": ("Packed.least10",),
}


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


def audit(name, output):
    if name == "Audit" and "'Rings.rules' does not depend on any axioms" not in output:
        raise SystemExit("Missing move-rule check")
    for theorem in REPORT.get(name, ()):
        if f"'Rings.{theorem}' depends on axioms: {STANDARD}" not in output:
            raise SystemExit(f"Unexpected axiom report for {theorem}")
    if "sorryAx" in output:
        raise SystemExit(f"Unproved declaration in {name}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    cli.add_argument("--group", choices=["general", "short", "all"], default="all")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--recheck", action="store_true", help="add leanchecker replay")
    cli.add_argument("--negative", action="store_true", help="require rejection of a false word")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("Use a positive job count")
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="ring-check-") as tmp:
        work = Path(tmp)
        for src in (HERE / "lean").glob("*.lean"):
            shutil.copyfile(src, work / src.name)
        for module in SHARED:
            source = HERE.parent / "clique-tree" / "lean" / (module + ".lean")
            shutil.copyfile(source, work / source.name)
        env = {**os.environ, "LEAN_PATH": str(work), "LEAN_NUM_THREADS": "2"}
        command = [str(lean), "-j2", "-M6200", "-s131072", "-DElab.async=false"]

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

        def series(order):
            for module in order:
                build(module)

        series(GENERAL + COMPUTE + TAIL)
        if args.group in ("short", "all"):
            series(PUZZLE + DIRECT)
        if args.group == "all":
            build("Chunks")
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                list(pool.map(series, reversed(BRANCHES)))
        if args.negative:
            # The right answer word is 0x48222805850. Flip the bit for n=2.
            (work / "Wrong.lean").write_text(
                "import Tape\nopen Rings.Packed\nset_option maxHeartbeats 0\n"
                "set_option maxRecDepth 65536\n"
                "theorem false_word : check 4 46 0x48222805851 = true := rfl\n",
                encoding="utf-8",
            )
            bad = run("Wrong")
            if not (bad.returncode and "error" in bad.stdout and
                    "check 4 46" in bad.stdout and "rfl" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected the altered 46-bit word to fail")
            print("Lean rejected the changed winner.")
    print(f"All requested ring proof checks passed ({args.group}).")


if __name__ == "__main__":
    main()
