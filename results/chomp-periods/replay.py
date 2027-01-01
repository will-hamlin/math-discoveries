"""Replay the Chomp period, onset and ordering criterion proof with Lean and mathlib 4.33.1."""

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
LOCAL = "Game Finite Opening Frequency Minima Weights Slots Match Sandwich Ranks Sources Deletion Skipped Records Errors Queue Plateau Routing Pairs Forever Orders Rows Cascade Audit".split()
SOURCE = {
    "Queue": "eight",
    "Plateau": "eight",
    "Routing": "eight",
    "Pairs": "eight",
    "Forever": "eight",
    "Orders": "eight",
    "Ranks": "hidden-rows",
    "Sources": "hidden-rows",
    "Game": "chomp-growth",
    "Finite": "chomp-growth",
    "Opening": "chomp-growth",
    "Frequency": "chomp-growth",
    "Minima": "chomp-growth",
    "Weights": "chomp-growth",
    "Slots": "chomp-growth",
    "Match": "chomp-growth",
    "Sandwich": "chomp-growth"
}
AUDIT = set([
    "Chomp.losing_iff",
    "Chomp.cover",
    "Chomp.freeze",
    "Chomp.propagation",
    "Mex.Stream.plateau",
    "Mex.Stream.forever",
    "Mex.Stream.periodic",
    "Mex.order_bound",
    "Mex.permutation_bound",
    "Chomp.Pulse.ceiling",
    "Chomp.Pulse.start_bound",
    "Chomp.Pulse.stale",
    "Chomp.Pulse.booked_smaller",
    "Chomp.Pulse.budget_bound",
    "Chomp.Pulse.append_row",
    "Chomp.Pulse.effective",
    "Chomp.Pulse.any_period",
    "Chomp.Pulse.boards",
    "Chomp.Scale.index_rule",
    "Chomp.Scale.recover",
    "Chomp.Scale.crossing",
    "Chomp.Scale.pair_test",
    "Chomp.Scale.order_criterion",
    "Chomp.Scale.next_test",
    "Chomp.Scale.skipped_early",
    "Chomp.Scale.skipped_many",
    "Chomp.Scale.two_skips",
    "Chomp.Scale.adjacent_criterion",
    "Chomp.Scale.balance",
    "Chomp.Scale.record_test",
    "Chomp.Scale.distant_inversion",
    "Chomp.Scale.predicted_eq",
    "Chomp.Scale.from_rows",
    "Chomp.Scale.inversion_error",
    "Chomp.Scale.from_hits"
])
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
    "Deletion": "2e6cfb434641559e7c10a78f11ded044f578043f9bf2712579e18d68556ae55a",
    "Skipped": "ceb78ccaf051a15465b066a1dca481c6bb9fe2aba9402bfd4493f6b59efac046",
    "Records": "b87a7f91580bb7a62df10f5d1dffb554f0399861f92059bc1141e03cedbef976",
    "Errors": "696c8dd62c8c930c6b79c868b8f119c7f3bfed01171b74cc7690807398b58a74",
    "Queue": "d24ae15c90718767778d7d22f5b4b56ef0dd216f31ffcb8aab217a4c9ad0654f",
    "Plateau": "9b5c7465e72ac674a44882d38210a950dffcaf30e0ff47757d95dc16693eaf53",
    "Routing": "78cbb5cd02a2a01087027a0ce69309cd2d69339cd44e8cf347a022709ca52582",
    "Pairs": "43dd357542c862b372720d22e7e5e23eeb7d84d3d8de90f167e7e99a5605f5e2",
    "Forever": "7c4b3a084fc8ea556da62ffd424bafa547c01d0bcc9b4268973056f4f200a6c7",
    "Orders": "29e5dcf19c9ea03441c836b1689a230b40d34e71be150111555ae2f2a1cd5888",
    "Rows": "ef783a612d2d2aae6d62d831e6df3e14afde109815d0a85cef0084705386c205",
    "Cascade": "f47029ebccaa5ddb8aab951edc3e46d5ed7d83b25fabb1e93370bdd61d6b00d3",
    "Audit": "77fa27cd7ff9baabb717693dfab35a4d8fc4ed83f6feece699e92719a87edb41"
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
    with tempfile.TemporaryDirectory(prefix="cascade-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            folder = HERE.parent / SOURCE[mod] if mod in SOURCE else HERE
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
            path.write_text("import Cascade\nexample (n : Nat) : Chomp.Pulse.budget n ≤ n ^ (n * Nat.sqrt n) := Chomp.Pulse.budget_bound n\n", encoding="utf-8")
            bad = run("Altered")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered proof to be rejected")
            print("Lean rejected the altered conclusion.")
            path.write_text(
                "import Skipped\nopen Chomp Chomp.Scale\n"
                "example {p r : Nat} (a : Start p r) :\n"
                "    (unused (p-1) r).card + oldHits p = A p + 1 := index_rule a\n",
                encoding="utf-8")
            bad = run("Altered")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered row index to be rejected")
            print("Lean rejected the altered row index.")
    print("Chomp period, onset and ordering criterion proof passed.")


if __name__ == "__main__":
    main()
