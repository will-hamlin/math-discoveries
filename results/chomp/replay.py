"""Replay the Chomp extension proofs from source, using Lean 4.33.1 and Std."""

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
LOCAL = "Counting Four Missing Majority Reach Audit".split()
AUDIT = set("""staircase first_unique second_unique third_unique fourth_unique never_extends all_large seven by_second by_last_sharp baseline all_prefixes strict_prefixes extension_bound strict_bound majority strict_majority reach too_long scaled""".split())
PIN = {
    "Audit": "cfc94fd3e27d80fcfde3f76bc8b616eb4814de7eb2b366da2ccb16ca92199db5",
    "Counting": "a54b1e5310c88f9b00258172bb993d25b31c3c82f05fee13ae354ce38ed1a2d2",
    "Four": "945f4837dddcca6d8880620ebbf4492507d0fd64ce6d189b54e685eaece98907",
    "Majority": "d7244c90f537958f123c350b5d1cad56a179f338494632ab3e69c49d8ba804f0",
    "Missing": "c8c8b2dcf698fbc0b3ba55c011a5df5944e757a1b61143d9cfabf7f4c2f8f519",
    "Reach": "d885c111ba528e3457a8c71b094010d15d82d47c4f847101f4b8c52e6d7b1b92"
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
            r"'Four\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a false theorem")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="chomp-extension-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            src = HERE / "lean" / (mod + ".lean")
            if mod not in PIN:
                raise ValueError(f"Missing digest for {mod}")
            else:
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
            path = work / "FalseBound.lean"
            path.write_text(
                "import Majority\n"
                "example (a : Nat) (h : 3 ≤ a) : "
                "4 * Four.good a ≤ a*a - 100 := Four.extension_bound h\n",
                encoding="utf-8",
            )
            bad = run("FalseBound")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the false bound to be rejected")
            print("Lean rejected the altered inequality.")
    print("All Chomp extension proofs passed.")


if __name__ == "__main__":
    main()
