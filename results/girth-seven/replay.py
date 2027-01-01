"""Check the girth bound against Quintero's pinned Lean project."""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REV = "bd2afbfd9ce209f56c636f6b78f1b0f335772d41"
EXPECTED = {
    "SevenCycle.noLink",
    "SevenCycle.darkDegree",
    "SevenCycle.efficient",
    "SevenCycle.exception_iff",
    "SevenCycle.seven_well",
    "WellVECovered.no_girth_7_efficient_dom",
    "SevenCycle.girth_bound",
    "SevenCycle.conjecture_5_6",
    "SevenCycle.dominated_bound",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(output):
    if "sorryAx" in output or "declaration uses `sorry`" in output:
        raise ValueError("Unproved statement")
    reports = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        output,
    )
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses {extra}")
    missing = EXPECTED - {name for name, _ in reports}
    if missing:
        raise ValueError(f"Missing audit reports for {missing}")


def check(project, recheck, negative):
    """Use the project's toolchain and only the paths set up by Lake."""
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.34.1," not in version:
        raise SystemExit(f"Unexpected Lean version {version}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="girth-seven-") as tmp:
        work = Path(tmp)
        env = dict(os.environ)
        paths = [str(work)] + [
            str((project / entry).resolve())
            for entry in env["LEAN_PATH"].split(os.pathsep) if entry
        ]
        env["LEAN_PATH"] = os.pathsep.join(paths)
        env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.34.1"
        env["LEAN_NUM_THREADS"] = "4"
        shutil.copyfile(HERE / "lean" / "SevenCycle.lean", work / "SevenCycle.lean")

        def run(*cmd):
            return subprocess.run(
                cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
            )

        result = run("lean", "-j4", "-s65536", "-o", "SevenCycle.olean", "SevenCycle.lean")
        print(result.stdout, flush=True)
        result.check_returncode()
        audit(result.stdout)
        if recheck:
            print("Replaying SevenCycle in the kernel", flush=True)
            result = run("leanchecker", "--verbose", "SevenCycle")
            print(result.stdout[-1000:], flush=True)
            result.check_returncode()
        if negative:
            # Alter the proved size of a minimal independent isolating set on C7.
            (work / "Control.lean").write_text(
                "import SevenCycle\n"
                "example {A : Finset (Fin 7)}\n"
                "    (h : WellVECovered.IsMinIndepVEDom (SimpleGraph.cycleGraph 7) A) :\n"
                "    A.card = 3 := SevenCycle.seven_size h\n",
                encoding="utf-8",
            )
            result = run("lean", "-j4", "Control.lean")
            if not (result.returncode and "type mismatch" in result.stdout.lower()
                    and "seven_size" in result.stdout and "A.card = 3" in result.stdout):
                print(result.stdout[-1200:])
                raise SystemExit("Expected rejection of the altered cardinality")
            print("Lean rejected the altered cardinality.")
    print("All girth-seven checks passed.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--project", type=Path, default=os.environ.get("WELL_VE_PROJECT"))
    cli.add_argument("--recheck", action="store_true", help="also run leanchecker")
    cli.add_argument("--negative", action="store_true", help="try an altered cardinality")
    cli.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.inside:
        check(Path.cwd(), args.recheck, args.negative)
        return
    if args.project is None:
        raise SystemExit("Set WELL_VE_PROJECT or pass --project as described in README.md")
    project = args.project.resolve()
    rev = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=project, text=True
    ).strip()
    if rev != REV:
        raise SystemExit(f"Expected Quintero's project at {REV}, found {rev}")
    subprocess.run(
        ["git", "diff", "--exit-code", "HEAD", "--", "WellVECovered",
         "lake-manifest.json", "lakefile.toml", "lean-toolchain"],
        cwd=project, check=True,
    )
    subprocess.run(["lake", "build", "WellVECovered.GirthSeven"], cwd=project, check=True)
    cmd = ["lake", "env", sys.executable, "-B", str(HERE / "replay.py"), "--inside"]
    if args.recheck:
        cmd.append("--recheck")
    if args.negative:
        cmd.append("--negative")
    subprocess.run(cmd, cwd=project, check=True)


if __name__ == "__main__":
    main()
