"""Replay the three-row Chomp growth proof with Lean and mathlib 4.33.1."""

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
LOCAL = "Game Finite Opening Frequency Minima Weights Slots Match Delay Sandwich Excess Ranks Pressure Lag MassBounds Hits Main Audit".split()
AUDIT = set("""exists_cell losing_iff diagonal_injective diagonal_max propagation openings exclusive column_criterion frequency answer minimum_iff future_freeze ordered_iff Scale.permanent_bound Scale.slot_budget Scale.both Scale.at_host Scale.long_bound Scale.row_floor Scale.row_ceiling Scale.density_mass Scale.x_floor Scale.x_ceiling Scale.lag_upper Scale.lag_lower Scale.incoming_count Scale.reversed_total Scale.pressure Scale.trade Scale.diagonal_mass Scale.start_mass Scale.few_starts Scale.high_hits Scale.many_hits Scale.dyadic Scale.enough Scale.density Scale.frequent Scale.unbounded Scale.losing_boards Scale.winning_bites""".split())
PIN = {
    "Audit": "28ac9e8e6c26e8fd307e138a0156b17dee8f0b94d25cac2a6a0b58b8287900ce",
    "Delay": "4b6f55930af5f8275ba1e67e3f5a81ba1cc0dba61765eadf37502057c0764872",
    "Excess": "fb9bef846f1dc9465f098f9adeb12d0900e9ce7b81afa504219b499205bca6a1",
    "Finite": "dc567efc71ca99a1ca75dd5da8b8e697c3d429d7c25aa59053ebce58e044c060",
    "Frequency": "7cb73f444b46a7ea9084b4085c268f23a07f189960a2266dc202fcce499ba0bf",
    "Game": "b3544f0f55da72d52ccd9d0f1bd6a0759d8672d75cae1d22d936e6c3fab50bb1",
    "Hits": "a4e7e479e96019680aa43f1d05f0aa82d824f0a347d2059d6323cb16c19d2c80",
    "Lag": "30c22e30558470ebf675901e90a9c3e98090700e9bd09e1b4792b2919fb26702",
    "Main": "dbf23693d31058db15a23dd3f6cecc797bc87868fd71a73cdfd20c332ab6ca95",
    "MassBounds": "ac1a8b16dc7113c0e27ee505b315814162b9dc5983de0800c43eac55baac2d67",
    "Match": "ddec067b9d328aeb5dc84d726606a072008b6504d0dc6f0edfa184feac038440",
    "Minima": "e3ac45ab68ed87eda30f182c381fdef2a57949eae0c87946fffba9ee97b5ee44",
    "Opening": "5e756de0dd22f2f481ba70cc29d64df0ce8bfa487ac9e12a17afa5c593a45b63",
    "Pressure": "1bfc3e1503da2b14d85e8004cd6c5bcd6dbeca2fb631b4513a56b98b406838f9",
    "Ranks": "70c4de3c900a93fecffbf11333cd9a773fc4960f12c6d2454e34b5b86890829c",
    "Sandwich": "c98f5298c0bc71be051f0173686bfdfe0fee1cee6565d9007cff077274a3531e",
    "Slots": "9c6514f337a7488de75262d00952895ae0eb612b1cf689366d314c94be157f0b",
    "Weights": "a30500746f77734cd4f8aba34c18d26c1e6caee15b95f08b1d12d559c7b1a874"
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
    with tempfile.TemporaryDirectory(prefix="chomp-growth-") as tmp:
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
            path = work / "AlteredBound.lean"
            path.write_text(
                "import Main\n"
                "example (K : Nat) : ∃ q : Nat, 1622*q+K < 1000*Chomp.D q := "
                "Chomp.Scale.unbounded K\n",
                encoding="utf-8",
            )
            bad = run("AlteredBound")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered proof to be rejected")
            print("Lean rejected using the 1.621 proof at 1.622.")
    print("Three-row Chomp growth proof passed.")


if __name__ == "__main__":
    main()
