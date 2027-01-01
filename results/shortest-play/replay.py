"""Replay the optimal-length proofs from source, using Lean 4.33.1 and Std."""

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
SHARED = {"Goal", "Project", "Shape", "Fold", "Five"}
LOCAL = """Goal Project Shape Fold Five Clock Length Question Reduction Trace Error ForceCore Candidates
Necessary Suff NearCore First NearNeed WideDefs WideMoves TwoShort
Steps Answer Consequences Audit""".split()
AUDIT = set("""rule d_loss r_loss lower cut odd lens divisible recover shadow
uncapped capped error_exact diagnostic restore shortlist necessary_shape
sufficient almost_restore least_pile near_necessary upper_wide stagger_reply
near_sufficient main_rows all_moves at_floor classification timing tied_top
all_positive from_three interior top_grows sample""".split())
PIN = {
    "Goal": "3afe438f64c78a2dea5cfa73ba714747c6eac4bb530dc6b716c20844184bfa2e",
    "Clock": "997098e8b7542f7f6658f58af20b0a78ca9c012a5ff92e8270582f965acd4fcc",
    "Length": "31dbb231e5905a2d1bd6bd8e7bc6fa854bd87159bb3c36cce8deafbe27037931",
    "Question": "154020c19ec7d06675f7d6a55f54a437702d3ef627b6db557e1d3ffd0c881c6f",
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
            r"'Seven\.Clock\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    with tempfile.TemporaryDirectory(prefix="optimal-lengths-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            location = HERE.parent / "seven-piles" if mod in SHARED else HERE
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
            path = work / "Consequences.lean"
            source = path.read_text(encoding="utf-8")
            needle = "D ⟨1,1,1,1,2,11⟩=14"
            wrong = "D ⟨1,1,1,1,2,11⟩=12"
            if source.count(needle) != 1:
                raise ValueError("Missing sample length")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Consequences")
            if not (bad.returncode and "error" in bad.stdout and "omega" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong length to fail")
            print("Lean rejected the altered game length.")
    print("All optimal-length proofs passed.")


if __name__ == "__main__":
    main()
