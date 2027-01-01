"""Replay the period and sharpness proofs from source, using Lean 4.33.1 and Std."""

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
LOCAL = """Goal Clock Choice Order Arena Transfer Height Nim Permute Face Mirror Table Rows CheckTable Diagonal Border Sharp Stairs Tight Audit""".split()
AUDIT = set("""Arena.law Arena.transfer Arena.period Arena.outcome
Nim.perm Nim.all_rows Nim.checked Nim.diagonal Nim.border Nim.window Nim.period Nim.answered Nim.repeat_pairs Nim.puzzle Nim.openings Nim.million
Stairs.formula Stairs.roof_formula Stairs.winner_tight Stairs.length_tight""".split())
PIN = {
    "Goal": "3afe438f64c78a2dea5cfa73ba714747c6eac4bb530dc6b716c20844184bfa2e",
    "Clock": "997098e8b7542f7f6658f58af20b0a78ca9c012a5ff92e8270582f965acd4fcc",
    "Nim": "daa5ea53bcaaf83ce0953ab9b0999c19daa0e12dc2b814e6148dd51ff0c1df63",
    "Arena": "9749729d567c1a831c8f0955993eda8eab2ddcf6ff866595bfe49f8bc175b59e",
    "Stairs": "415f74905a3865a65c5bad95c38a4c0a123692a384157232a16d7666ab0c4949",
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
            r"'Pass\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    with tempfile.TemporaryDirectory(prefix="pass-length-") as tmp:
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
            path = work / "Sharp.lean"
            source = path.read_text(encoding="utf-8")
            needle = "D [0,0,0,0,0] (3+2*t)=5+2*t"
            wrong = "D [0,0,0,0,0] (3+2*t)=6+2*t"
            if source.count(needle) != 1:
                raise ValueError("Missing sample length")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Sharp")
            if not (bad.returncode and "error" in bad.stdout and "unsolved goals" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong length to fail")
            print("Lean rejected the altered game length.")
    print("All period and sharpness proofs passed.")


if __name__ == "__main__":
    main()
