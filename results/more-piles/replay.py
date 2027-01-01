"""Replay the cap, threshold, length and sharpness proofs from source, using Lean 4.33.1 and Std."""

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
SHARED = {"Goal": "seven-piles", "Clock": "shortest-play"}
BASE = "Choice Order Arena Transfer Height Nim Permute Face Mirror Table Rows CheckTable Diagonal Border Sharp".split()
SHARED.update(dict.fromkeys(BASE, "pass-length"))
LOCAL = ["Goal", "Clock"] + BASE + """CapGame Counts Tally Classes Quick Delay Scores Formula Carry Exchange Ones Period Arrange Finite Cells Cover Edges Checked Independent SmallCaps Bellman Pair AllCaps Example Cliff Audit""".split()
AUDIT = set("""law equal clipped fourth zone_child cold_iff scored formula local_period from_boundary Check.checked Check.all_rows Check.two_free Check.small_base Pair.bridge all_caps only_flip free_pile repeat_period puzzle by_total total_sharp unrestricted openings poster twos_length cliff extra_pile""".split())
PIN = {
    "Cliff": "ddb75692344857fddcb23a7d9d3cecfd1f8f659ecb105db3d8e401c5316b85d9",
    "Goal": "3afe438f64c78a2dea5cfa73ba714747c6eac4bb530dc6b716c20844184bfa2e",
    "Clock": "997098e8b7542f7f6658f58af20b0a78ca9c012a5ff92e8270582f965acd4fcc",
    "Arena": "9749729d567c1a831c8f0955993eda8eab2ddcf6ff866595bfe49f8bc175b59e",
    "CapGame": "f05a829a33a3b8e40ccbfd28dfcae3a112181317a847bed73e0c1402f789a37f",
    "Counts": "6dc604fe34562f0e9d214d4474b6524b99109492f1be290662902b5ec451c079",
    "Classes": "6fb4a64ee3f24c7912318ef1fb878c5e32dae87f37c4684f9af96a8505b89d8b",
    "Formula": "d69f9ef53a543117fa63865eed6a2598bf77593e70518035b69b6353966384dd",
    "AllCaps": "19919f9e2853c03fed98a201c39f9722623164c07b888fa9ec325f6dea760a4c",
    "Example": "113b549b17cfd8e8faf0d14a5ca1c69a18297586396392f2310d4fe4e2a2d766"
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
            r"'Caps\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong game length")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="more-piles-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            location = HERE.parent / SHARED[mod] if mod in SHARED else HERE
            src = location / "lean" / (mod + ".lean")
            if mod in PIN:
                actual = hashlib.sha256(src.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
                if actual != PIN[mod]:
                    raise ValueError(f"Statement mismatch in {src.name}: {actual}")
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
            path = work / "Example.lean"
            source = path.read_text(encoding="utf-8")
            needle = "L 1000 (2000001::List.replicate 2001 1)=2000003"
            wrong = "L 1000 (2000001::List.replicate 2001 1)=2000004"
            if source.count(needle) != 1:
                raise ValueError("Missing sample length")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Example")
            if not (bad.returncode and "error" in bad.stdout and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong length to fail")
            print("Lean rejected the altered game length.")
    print("All cap and length proofs passed.")


if __name__ == "__main__":
    main()
