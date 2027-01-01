"""Replay the rational-line periodicity proofs from source, using Lean 4.33.1 and Std."""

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
LOCAL = "Game Periodicity Late Every Audit".split()
AUDIT = set("step realize result single branching starts on_lines eventual denominator necessary_period necessary_start diagonal late no_start problem58 three_moves million off_grid all_diagonals every_offset".split())
PIN = {
    "Game": "d25216db4f09e05586833b38c52d56714acaec84e85e0595ab40a198b699084e",
    "Periodicity": "5c58793c9b9c7a3937973e3bf7ee9bd22689a817a4747b77adda3563ac47bbb9",
    "Late": "d3af83dcfbbb58b37c5ebcefdc5eaef53007674bdc783a03ee0361f31bd46151",
    "Every": "5b84c1320003cf978ed3682115b3568f652bee24ef810a53ffdf448a13311a8d",
    "Audit": "486a1cce311a90337a40609e4c3a7ae949dfa585ba3478b8239df176616076b8"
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
            r"'Lines\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong starting index")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="diagonal-period-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            src = HERE / "lean" / (mod + ".lean")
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
            path = work / "Late.lean"
            source = path.read_text(encoding="utf-8")
            needle = "4 ∣ T ∧ 999999≤N"
            wrong = "4 ∣ T ∧ 999998≤N"
            if source.count(needle) != 1:
                raise ValueError("Missing sample onset")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Late")
            if not (bad.returncode and "error" in bad.stdout and "omega could not prove" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong onset to fail")
            print("Lean rejected the altered starting index.")
    print("All rational-line proofs passed.")


if __name__ == "__main__":
    main()
