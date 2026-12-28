"""Verify the 8 by 8 LinkStones results and build the Lean proofs in a fresh directory."""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import verify
from openings import verify_all
from prepare import LeanData

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
CORNER_PIN = "034f72dcfe392d015102394d42ad276600a7697bfbadfa3d2c2162246cf87f97"
OPENING_PIN = "8679c3be8da978dda652581114bd64d331cac8ca2c55e4440695569b104502f3"
BASE = ("Common", "Proof", "Symmetry", "Bits", "Pieces", "Combine", "Packed", "Replay")
CORNER = ("Goal", "Result", "Compare")
OPENINGS = ("OpeningGoal", "Classify", "Book", "All")
AXIOMS = "[propext, Classical.choice, Quot.sound]"
REPORTS = {
    "Result": ("LinkStones.corner", "LinkStones.afterB1", "LinkStones.afterA2",
               "LinkStones.afterBoth"),
    "Compare": ("checkedCorner",),
    "Puzzle": ("LinkStones.only_c3",),
    "All": ("LinkStones.all_openings",),
}


def tools(folder=None):
    if folder:
        return Path(folder).resolve()
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    local = home / "toolchains" / ("leanprover--lean4---v" + VERSION) / "bin"
    if local.is_dir():
        return local
    lean = shutil.which("lean")
    if lean:
        return Path(lean).parent
    raise SystemExit("Install Lean " + VERSION + " or supply --bin PATH_TO_ITS_BIN_FOLDER")


def check_goal(work: Path, module: str, name: str, expected: str):
    # The statement pin, normalized to LF for cross-platform downloads.
    h = hashlib.sha256(b"math-kit/statement/1\0" + name.encode("ascii") + b"\0")
    for source, label in [(module + ".lean", "Expected.lean"), ("Common.lean", "Common.lean")]:
        data = (work / source).read_bytes().replace(b"\r\n", b"\n")
        h.update(label.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
    if h.hexdigest() != expected:
        raise SystemExit(f"{name} or the game rules differ from the frozen statement")
    print("Statement pin", name, expected, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    parser.add_argument("--recheck", action="store_true",
                        help="also replay the exported declarations using leanchecker")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--corner-only", action="store_true",
                      help="verify just the corner and the three illustrated replies")
    mode.add_argument("--openings-only", action="store_true",
                      help="verify just the classification of all 64 openings")
    mode.add_argument("--puzzle-only", action="store_true",
                      help="verify just the short four-empty-square puzzle")
    args = parser.parse_args()
    modules = ("Common", "Proof") if args.puzzle_only else BASE
    if not args.openings_only and not args.corner_only:
        modules += ("Puzzle",)
    if not args.openings_only and not args.puzzle_only:
        modules += CORNER
    if not args.corner_only and not args.puzzle_only:
        modules += OPENINGS
    folder = tools(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = folder / ("lean" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION} to reproduce this build")

    with tempfile.TemporaryDirectory(prefix="linkstones-") as tmp:
        work = Path(tmp)
        for module in modules:
            name = module + ".lean"
            shutil.copyfile(HERE / "lean" / name, work / name)
        if "Compare" in modules:
            check_goal(work, "Goal", "CornerGoal", CORNER_PIN)
            with (work / "board.bin").open("xb") as stream:
                counts = verify(export=LeanData(stream))
            print("Corner patterns, choices, explicit replies", counts, flush=True)
        if "All" in modules:
            check_goal(work, "OpeningGoal", "OpeningGoal", OPENING_PIN)
            with (work / "open.bin").open("xb") as stream:
                verify_all(stream=stream, verbose=True)
        env = {**os.environ, "LEAN_PATH": str(work)}
        for module in modules:
            print("Checking", module, flush=True)
            cmd = [str(lean), "-j1", "-M4900", "-DElab.async=false", "-o",
                   module + ".olean", module + ".lean"]
            result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            for name in REPORTS.get(module, ()):
                if f"'{name}' depends on axioms: {AXIOMS}" not in result.stdout:
                    raise SystemExit(f"Unexpected axiom report for {name}")
        if args.recheck:
            checker = folder / ("leanchecker" + suffix)
            # Replay the two large proofs separately to bound peak memory.
            for module in modules:
                subprocess.run([str(checker), "--verbose", module], cwd=work,
                               env=env, check=True)
    if "Puzzle" in modules:
        print("Verified the puzzle. Only C3 alone wins.")
    if "Compare" in modules:
        print("Verified the corner opening and all three replies.")
    if "All" in modules:
        print("Verified the complete map. Exactly 32 of the 64 openings win.")


if __name__ == "__main__":
    main()
