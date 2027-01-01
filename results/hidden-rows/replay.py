"""Replay the Hidden-row Chomp proof with Lean and mathlib 4.33.1."""

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SHARED = "Game Finite Opening Frequency Minima Weights Slots Match Sandwich".split()
LOCAL = SHARED + "Ranks Sources Path Columns Pool Waiting Payments Separation Late Gap Corners Hidden Audit".split()
AUDIT = {
    "exists_cell",
    "losing_iff",
    "cover",
    "diagonal_strict",
    "freeze",
    "propagation",
    "exclusive",
    "openings",
    "frequency",
    "minimum_later",
    "Scale.permanent_bound",
    "Scale.row_floor",
    "Scale.row_ceiling",
    "Scale.complement",
    "Scale.half_A",
    "Scale.third_A",
    "Scale.reach",
    "Scale.source_lower",
    "Scale.source_upper",
    "Scale.double_bound",
    "Scale.complementary",
    "Scale.column_budget",
    "Scale.row_budget",
    "Scale.pool",
    "Scale.visit_budget",
    "Scale.interval_budget",
    "Scale.pairs_budget",
    "Scale.cost_large",
    "Scale.excess_budget",
    "Scale.square_early",
    "Scale.late_square",
    "Scale.combine_square",
    "Scale.saving",
    "Scale.many_diagonals",
    "Scale.uniform_reach",
    "Scale.ratios",
    "Scale.two_corners",
    "Scale.fixed_gap_iff",
    "Scale.bottom_limit",
    "Scale.width_limit",
    "Scale.threshold_info",
    "Scale.exact_threshold",
    "Scale.hidden",
    "Scale.different_squares",
    "Scale.sealed_iff",
}
PIN = {
    "Game": "b3544f0f55da72d52ccd9d0f1bd6a0759d8672d75cae1d22d936e6c3fab50bb1",
    "Finite": "dc567efc71ca99a1ca75dd5da8b8e697c3d429d7c25aa59053ebce58e044c060",
    "Opening": "5e756de0dd22f2f481ba70cc29d64df0ce8bfa487ac9e12a17afa5c593a45b63",
    "Frequency": "7cb73f444b46a7ea9084b4085c268f23a07f189960a2266dc202fcce499ba0bf",
    "Minima": "e3ac45ab68ed87eda30f182c381fdef2a57949eae0c87946fffba9ee97b5ee44",
    "Weights": "a30500746f77734cd4f8aba34c18d26c1e6caee15b95f08b1d12d559c7b1a874",
    "Slots": "9c6514f337a7488de75262d00952895ae0eb612b1cf689366d314c94be157f0b",
    "Match": "ddec067b9d328aeb5dc84d726606a072008b6504d0dc6f0edfa184feac038440",
    "Sandwich": "c98f5298c0bc71be051f0173686bfdfe0fee1cee6565d9007cff077274a3531e",
    "Ranks": "bce4fedd1f1bb6beda8799dccba2fd1487529f98726b280292410af74e586657",
    "Sources": "125a27d91907399dc9e168ba3ef0196e96d5aa54059d49dc4365ae83ea87bb3e",
    "Path": "a5780be86899268c5a8b59e495eee5a9062b3025c5f6446c1d37e625954c62bb",
    "Columns": "ad943a3cd1d65dd2b2aad7e8b9fe3cd98c24e6870df8e0893328e28711058a99",
    "Pool": "3a7d3eb04059a71da64516b0373e1750c49a0c153dd586e75be953a4c11313b5",
    "Waiting": "b83eb1926bb4c917e25c523d515c29b7d09132bf26fb14cb8f1aef257d1357b5",
    "Payments": "9917eafdafac13a2af55db73c7cba94d6dac2b8b164f7c1496ddd009eeec632d",
    "Separation": "333f33c56c77b80669a4ac8130154d1832fdbf9a7df6dc75433fb97257966217",
    "Late": "97d37e42fa82a2494b738e99fb807c57dd90efbd766ca35b0d62ab3fc4bcaed5",
    "Gap": "f9acce07b99e65ad5e84cac324977a700c6a9fdc946d0a9e03f3078e120f2dee",
    "Corners": "a82e355969caadca73d7328577d5676397e571074b3e17cce92e220ef309166a",
    "Hidden": "5b95b0379b752b80c3a4d76c73f37cc9ea4c6f3a7d45892e18cc094afaa7b9d8",
    "Audit": "fbffde18e12f108db5e601e07b564f2620552b4a49e41dd8627a7ccea05c89e8"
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
            r"'Chomp\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of an altered conclusion")
    cli.add_argument("--packages", type=Path, default=os.environ.get("CHOMP_PACKAGES"),
                     help="directory containing compiled mathlib and its packages")
    args = cli.parse_args()
    packages = (args.packages or (HERE.parent.parent / "formal/.lake/packages")).resolve()
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Run lake exe cache get in formal/ or supply --packages")
    paths = [str(p) for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="hpub-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            folder = HERE.parent / "chomp-growth" if mod in SHARED else HERE
            src = folder / "lean" / (mod + ".lean")
            if mod not in PIN:
                raise ValueError(f"Missing digest for {mod}")
            actual = hashlib.sha256(src.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            if actual != PIN[mod]:
                raise ValueError(f"Statement mismatch in {src.name}: {actual}")
            shutil.copyfile(src, work / src.name)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(work), *paths]),
               "LEAN_NUM_THREADS": "2"}
        command = [str(lean), "-j2", "-M4200", "-s65536", "-DElab.async=false"]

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
            path = work / "Altered.lean"
            path.write_text(
                "import Hidden\n"
                "example (n : Nat) : 832*Chomp.D n ≤ 1663*n+831 := "
                "Chomp.Scale.diagonal_ceiling n\n",
                encoding="utf-8",
            )
            bad = run("Altered")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered proof to be rejected")
            print("Lean rejected the use of the proof with an altered conclusion.")
    print("Hidden-row Chomp proof passed.")


if __name__ == "__main__":
    main()
