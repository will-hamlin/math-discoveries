"""Replay the six-pile proofs from source, using Lean 4.33.1 and Std."""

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
LOCAL = """Goal Question Inputs Formula Ranges Shrink Box Carry
Local Game Answer Tail TailBox TailCarry TailLocal Obstruction
Probes Classification Far Trial Extra AllInputs Puzzle Minimal Audit""".split()
AUDIT = set("""mem_picks box carry local_rule move complete raise_one raise_all
recursion formula winner increment answer Tail.box Tail.carry Tail.local_rule Tail.formula
obstruction remainder_two slices all_positions higher sound_far constraints four_tests
last_gap bridge extra_works limits on_two complete_classification repeat_center before puzzle
exception exceptional_region minimal""".split())
PIN = {
    "Goal": "9a81a9e36620f79adc1cf8df890b77a9c190a660743320021e7a0e526fd9f258",
    "Question": "57342115f1362a0b022add7c1cb5abedbc11f1eed3bd9ddebddb13416a4aafe8",
    "Inputs": "97df1a5a731b790ee4d9754641445d0499819ad1df371871ef15d317095bfb18",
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
            r"'Six\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong winning move")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="six-piles-") as tmp:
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
            path = work / "Puzzle.lean"
            source = path.read_text(encoding="utf-8")
            needle = "⟨1,7,8,9+2*k,9+2*k,13+2*k⟩"
            wrong = "⟨1,7,8,9+2*k,10+2*k,12+2*k⟩"
            if source.count(":= " + needle) != 1:
                raise ValueError("Missing opening")
            path.write_text(source.replace(":= " + needle, ":= " + wrong), encoding="utf-8")
            bad = run("Puzzle")
            if not (bad.returncode and "error" in bad.stdout and ("omega" in bad.stdout or "unsolved goals" in bad.stdout)):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong move to fail")
            print("Lean rejected the altered winning move.")
    print("All six-pile proofs passed.")


if __name__ == "__main__":
    main()
