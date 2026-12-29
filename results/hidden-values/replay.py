"""Replay the hidden-card proofs from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SHARED = ("Counting", "Game", "Front", "Quiet", "Saturation")
LOCAL = ("Locks", "Core", "Sweep", "Parity", "CoinPile",
         "Strategy", "Desk", "Suffix", "FirstMove", "CountMoves",
         "AddLetter", "Peel", "Arrange", "Triangle", "Value",
         "Original", "Packets", "Scale", "Uniform", "Jump",
         "Audit")
AUDIT = {"singles", "appears", "newly", "witness",
         "covers", "persist", "wide", "many",
         "active", "core_in", "fixed", "core_same",
         "count_step", "fewer", "next_key", "start",
         "hit", "clear_all", "sweep_small", "same_size",
         "forced_sweep", "possible", "exact_count", "fresh_bound",
         "below", "lower_equal", "parity", "one",
         "none_free", "greater", "down", "same_value",
         "no_change", "active_reply", "coin_reply", "classify",
         "tied_supply", "distinct_moves", "Desk.simple", "Desk.ready",
         "Desk.hidden", "Desk.separate", "Desk.exposed", "Desk.plain_free",
         "Desk.free", "Desk.visible", "Desk.within", "Desk.two",
         "Desk.absent", "Desk.protects", "Desk.remaining", "Desk.released",
         "Desk.outcome", "Desk.first_named", "Desk.small_key", "Desk.only_key",
         "Desk.exact_sweep", "Desk.winning", "Desk.puzzle", "Desk.extra_H",
         "Desk.encode", "Desk.unique_mask", "Desk.idle", "Desk.legal",
         "Desk.all", "Desk.bijection", "Desk.openings", "Desk.flip",
         "Desk.membership", "Desk.verdict", "Desk.nodup_flips", "Desk.formula",
         "Desk.allowed", "Desk.nine", "future", "next",
         "near", "batch", "left_over", "reveal",
         "arrange", "twice", "increasing", "block",
         "small", "same_block", "same_slot", "find_block",
         "residue", "aim", "big_move", "high_target",
         "smaller", "different", "jm", "maximum",
         "Desk.normal", "Desk.ordinary_count", "Desk.cards_left", "Desk.opening_value",
         "Desk.both_values", "complete_next", "accessible", "all_count",
         "divisible", "after_batches", "package_rows", "prescribe",
         "unpack", "fits", "decode_band", "choose_count",
         "can_reach", "avoided", "grouped_value", "grouped_maximum",
         "Labels.in_play", "Labels.asleep", "Labels.clears", "Labels.blanks",
         "Labels.rewards", "Labels.amount", "Labels.all_labels", "Labels.cliff",
         "Labels.example_jump"}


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
            r"'StoneValues\.HiddenGame\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong number of one-letter changes")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="hidden-values-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for modules, folder in [(SHARED, HERE.parent / "tree-values"), (LOCAL, HERE)]:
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
            path = work / "AddLetter.lean"
            source = path.read_text(encoding="utf-8")
            if source.count("(flips 9).length=20") != 1:
                raise ValueError("Missing number of changes")
            path.write_text(source.replace("(flips 9).length=20", "(flips 9).length=19"), encoding="utf-8")
            bad = run("AddLetter")
            if not (bad.returncode and "decide" in bad.stdout and "false" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected the altered count to fail")
            print("The altered edit count was rejected.")
    print("All hidden-card proofs passed.")


if __name__ == "__main__":
    main()
