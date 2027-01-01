"""Replay the all-pile proofs from source, using Lean 4.33.1 and Std."""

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
SHARED = {"Height", "Clip", "Whole"}
LOCAL = "Height Clip Whole Dial Few Words AllAudit".split()
AUDIT = set("low hit separate select reach formula outcome periodic necessary cap_value attains example_family full_family ten_or_ninety separate_inside growth_needed growth_reach characterization".split())
PIN = {
    "Height": "06bba0af2f31d98a48cbc3a937e4a756abdf462aa2ffef80f35f7d3c8c87baab",
    "Clip": "3aaadeeeb76f424539a74aa12b5bd5ab67d7ee407bd5456edf03e97eb4e0106d",
    "Whole": "6e2340e55e5a5866079d23b6bd1d43670283b0f46c4aada88d696bf3fb522564",
    "Dial": "490a4943d0ddf00179687fb5e79b8184ab8b4600dcd4570e5736c89b181cf4c9",
    "Few": "65441b7abca87d2b48d4c51c9855f30b130b9f60524898339daf3e9923921c97",
    "Words": "296313363cb65ad8f1f52efe5d2a34f199dd17331ec7c1bdd9eaffc56ac7613c",
    "AllAudit": "4244b3607c78ba8b3e1105756c358c8a2609beba330f4fc1db1a611172ba7114"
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
    if module == "AllAudit":
        reports = re.findall(
            r"'Heights\.Dial\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong cap")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="all-piles-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            folder = HERE.parent / "height-test" if mod in SHARED else HERE
            src = folder / "lean" / (mod + ".lean")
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
            path = work / "Few.lean"
            source = path.read_text(encoding="utf-8")
            needle = "fun i => if i then 10 else 11"
            wrong = "fun i => if i then 1 else 11"
            if source.count(needle) != 1:
                raise ValueError("Missing sample cap")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Few")
            if not (bad.returncode and "error" in bad.stdout and "is false" in bad.stdout and "demo.w true" in bad.stdout):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong cap to fail")
            print("Lean rejected the altered cap.")
    print("All proofs for unequal pile limits passed.")


if __name__ == "__main__":
    main()
