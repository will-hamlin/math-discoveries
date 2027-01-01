"""Replay the two-chain periodicity proofs with Lean and mathlib 4.33.1."""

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
LOCAL = "Board Pattern Onset Stripe Four Uniform Least Output Play Audit".split()
AUDIT = set([
    "TwoChains.strict_order",
    "TwoChains.c_mem",
    "TwoChains.d_mem",
    "TwoChains.from_left",
    "TwoChains.from_right",
    "TwoChains.exact_moves",
    "TwoChains.no_same",
    "TwoChains.smaller",
    "TwoChains.wall_valid",
    "TwoChains.separate_valid",
    "TwoChains.zero",
    "TwoChains.one",
    "TwoChains.plain",
    "TwoChains.gated",
    "TwoChains.distinct",
    "TwoChains.plain_period",
    "TwoChains.exact_onset",
    "TwoChains.wall_onset",
    "TwoChains.unbounded",
    "TwoChains.finite_zero",
    "TwoChains.finite_information",
    "TwoChains.stripe",
    "TwoChains.two",
    "TwoChains.three",
    "TwoChains.bounded",
    "TwoChains.primitive_order",
    "TwoChains.detectable",
    "TwoChains.yes",
    "TwoChains.no",
    "TwoChains.promise",
    "TwoChains.no_bound",
    "TwoChains.no_period_one",
    "TwoChains.no_zero_test",
    "TwoChains.free3",
    "TwoChains.cut3",
    "TwoChains.free_period3",
    "TwoChains.cut_period3",
    "TwoChains.four_promise",
    "TwoChains.no_bound_four",
    "TwoChains.primitive_point",
    "TwoChains.point_spec",
    "TwoChains.start_zero",
    "TwoChains.no_certificate",
    "TwoChains.loses_iff",
    "TwoChains.period_iff",
    "TwoChains.losing_point",
    "TwoChains.losing_periods",
    "TwoChains.no_losing_bound",
    "TwoChains.no_losing_certificate"
])
PIN = {
    "Board": "da10f3b79d25859da2143fe303901a773bad17ec165a4ea8729f9a91f97f34ad",
    "Pattern": "be697f09766c0e626efe91e7935d2afcd0cfd44698df1b6c0849a9e2eb79806e",
    "Onset": "05ca372cc48f815d9513507f3e98573ec240a008f7da5b7df81f7d194996e450",
    "Stripe": "b36b873d41678396f4fd2d8b3226efe98c493547bf680a13a710f2ee1ce6d818",
    "Four": "8550d2d27481f3a167aa71bd2decdb510d8f95985143925b4975d25cd99e66f2",
    "Uniform": "bc4597245a77656124043dc0d9fd757a167add50cb9f21e34097a8ddccb757eb",
    "Least": "1ffa8491a6c303ace4d1eef5dcb7c81c0109e89a14ce52f14329446a017c557d",
    "Output": "01302978aaaf7354ac06fa0734366da82e1727f82612ffb9340bd74a25955c58",
    "Play": "98106fa22d4289efe9b6d0b88e3bc9504b6760de9b35a1bca189ed2490a04b97",
    "Audit": "79b2c9eb2825e12ddb9fe91056bb7095f9f8d6a515512b5b1ec6b530b09eb508"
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
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    with tempfile.TemporaryDirectory(prefix="two-chains-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            src = HERE / "lean" / (mod + ".lean")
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
            path.write_text("import Least\nopen TwoChains\nexample : Period3 (wall 8) 7 4 := (cut_period3 (M := 8) (by decide) 8 4).mpr ⟨by decide,by decide,le_rfl⟩\n", encoding="utf-8")
            bad = run("Altered")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered proof to be rejected")
            print("Lean rejected the altered conclusion.")
    print("Two-chain periodicity proofs passed.")


if __name__ == "__main__":
    main()
