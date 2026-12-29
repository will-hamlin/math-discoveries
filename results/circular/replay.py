"""Replay the three-row circular proof from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
BASE = ("Game", "Check", "Board", "Separation", "Rotation", "Tickets",
        "Accept", "Classify", "Replay", "Table", "Openings", "Second", "Replies", "Puzzle")
SEAMS = ("Seam14", "Seam41", "Seam10", "Seam40", "Seam30", "Seam60",
         "Seam20", "Seam50", "Seam70")
AUDIT = {"rules", "Valid.grow", "loss_rotate", "checked", "every_position",
         "all_starts", "who_wins", "period", "all_replies", "two_boards"}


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
            r"'Circular\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--logic", action="store_true",
                     help="only build the general lemmas and conditional results")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--recheck", action="store_true", help="add leanchecker replay")
    cli.add_argument("--negative", action="store_true", help="require rejection of a false table entry")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("Use a positive job count")
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="circular-check-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        table = Path(tmp) / "table.txt"
        shutil.copyfile(HERE / "table.txt", table)
        for src in (HERE / "lean").glob("*.lean"):
            shutil.copyfile(src, work / src.name)
        shutil.copyfile(HERE.parent / "columns" / "lean" / "Game.lean", work / "Game.lean")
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

        def series(order):
            for module in order:
                build(module)

        series(BASE)
        if not args.logic:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                list(pool.map(build, SEAMS))
            build("Audit")
        if args.negative:
            # A full single column is terminal and must be marked. Reverse its answer.
            lines = table.read_text(encoding="ascii").splitlines()
            terminal = int(lines[0].split()[7])
            values = lines[terminal].split()
            if values[-1] != "1":
                raise ValueError("Expected a marked terminal position")
            values[-1] = "0"
            lines[terminal] = " ".join(values)
            table.write_text("\n".join(lines) + "\n", encoding="ascii")
            run("Table").check_returncode()
            bad = run("Seam70")
            if not (bad.returncode and "(kernel) application type mismatch" in bad.stdout
                    and "check_page" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected a kernel error at the changed terminal position")
            print("The kernel rejected the altered table.")
    if args.logic:
        print("Conditional lemmas passed. The full table proof requires a run without --logic.")
    else:
        print("All three-row circular proofs passed.")


if __name__ == "__main__":
    main()
