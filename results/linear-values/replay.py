"""Replay the linear construction from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SHARED = ("Counting", "Game", "Front", "Saturation", "Quiet",
          "Pair")
LOCAL = ("Sets", "Region", "Join", "Cone", "Module",
         "Activation", "Selector", "Bank", "Fibers", "Letters",
         "Words", "Masks", "Build", "Scale", "Budget",
         "LinearSize", "SumOn", "Wood", "Charges", "Align",
         "Swap", "Options", "Multiplicity", "SmallForms", "GroupsOf",
         "PerVertex", "Thresholds", "Separation", "Orient", "Brackets",
         "Growth", "Lines", "Spare", "Tables", "Pencil",
         "Audit")
AUDIT = {"complete", "Embed.through", "Embed.open_at", "starts_union", "concat",
         "few", "hub_high", "original", "leaf_zero", "connect",
         "Data.simple", "Data.near", "Data.trigger", "Data.selector", "Data.pool_zero",
         "Data.bank_high", "Data.bank_hit", "Data.bank_miss", "Data.offer", "fields",
         "square4", "square8", "distinct_stamp", "coincide", "masks",
         "assemble", "scale", "block_width", "layout", "interval",
         "balance", "pay", "spans", "price", "linear",
         "lower", "close_by", "band", "Wood.Roots.simple", "Wood.Roots.scale",
         "Wood.Roots.links", "Wood.Roots.paid", "Wood.Roots.align", "Wood.Roots.Match.lift", "Wood.Roots.Match.preserves",
         "Wood.digits", "Wood.Roots.Classes.same", "Wood.Roots.Classes.bound", "Wood.forms_all", "Wood.fees",
         "Wood.copies", "Wood.Roots.classes", "Wood.Roots.rate", "Wood.representatives", "Wood.threshold_sum",
         "Wood.total_scores", "Wood.lower_forest", "Wood.comparison", "Wood.large", "Wood.separation",
         "Wood.oriented", "Wood.to_forest", "Wood.ordinary", "Wood.Roots.rate_for", "Wood.trace_left",
         "Wood.many_shapes", "Wood.copies_any", "Wood.fee_bound", "Wood.average", "Wood.policy_bound",
         "Wood.growth", "Wood.spare", "Wood.logarithms", "Coins.all_lines", "Coins.move",
         "Coins.state", "Coins.checkedRows", "Coins.played", "Coins.initial", "Coins.list_scores",
         "Coins.right", "Coins.center_reply", "Coins.equal", "Coins.testCoins", "Coins.classification",
         "Coins.unique", "Coins.available", "Coins.reply_center", "Coins.reply_dot", "Coins.reply_coin"}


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
            r"'StoneValues\.Linear\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a false multiplication-table entry")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="linear-values-") as tmp:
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
            path = work / "Letters.lean"
            source = path.read_text(encoding="utf-8")
            if source.count("#[0,1,2,3]") != 1:
                raise ValueError("Unexpected multiplication table")
            path.write_text(source.replace("#[0,1,2,3]", "#[0,0,2,3]"), encoding="utf-8")
            bad = run("Letters")
            if not (bad.returncode and "decide" in bad.stdout and "false" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected the altered table to fail")
            print("The altered multiplication table was rejected.")
    print("All linear-size proofs passed.")


if __name__ == "__main__":
    main()
