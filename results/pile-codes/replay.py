"""Replay the pile selection proofs from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
LOCAL = ("Piles", "Parity", "Pair", "Edge", "Code", "High", "Layers", "Aim",
         "Tally", "Bank", "Pascal", "Fibre", "Table", "Book", "Challenge", "Audit")
AUDIT = {
    "rule", "down", "diff", "pick_cons", "halve",
    "pair", "phase", "counts", "stats", "select_any",
    "select_step", "zero", "alone", "one_short", "at_sum",
    "exact_tail", "small", "unique", "onto", "bijection",
    "top", "strict", "next", "jump", "relax_pick",
    "depth", "ones", "lower_nonzero", "aim_pick", "aim_hit",
    "aim_forced", "aim_iff", "tally_eq", "twice", "blocks",
    "ways_zero", "balance", "bank_move", "pile_move", "count",
    "count_lower", "shot", "bits_full", "single_ways", "full_step",
    "size", "distribution", "pascal", "last", "above",
    "same_bottom", "same_value", "move_mem", "verify_table", "box_ok",
    "eight_label", "puzzle_count", "seven", "eight",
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


def audit(module, output):
    if "sorryAx" in output or "declaration uses `sorry`" in output:
        raise ValueError(f"Unproved declaration in {module}")
    if module == "Audit":
        reports = re.findall(
            r"'PileCodes\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong winning move")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="pile-codes-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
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

        for module in LOCAL:
            build(module)

        if args.negative:
            path = work / "Challenge.lean"
            source = path.read_text(encoding="utf-8")
            needle = "y=[40,20,9,0,0,0,0,0,0,0,0,0] ∧ a=7"
            if source.count(needle) != 1:
                raise ValueError("Missing final winning move")
            path.write_text(source.replace(needle, "y=[40,19,9,0,0,0,0,0,0,0,0,0] ∧ a=7"), encoding="utf-8")
            bad = run("Challenge")
            if not (bad.returncode and "error" in bad.stdout and "rfl" in bad.stdout):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong move to fail")
            print("Lean rejected the altered winning move.")
    print("All pile selection proofs passed.")


if __name__ == "__main__":
    main()
