"""Clean build and kernel replay for the column theorems using Lean 4.33.1."""

import argparse
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
BASE = ("Game", "Interval", "Detector", "Invariant", "Replay",
        "Openings", "Period", "StartList", "Audit")
PUZZLE = ("Line4", "Square", "Diamond", "Complete")
CORE = ("Paw", "Star", "Line3", "Triangle", "Line2", "Line1")
EXTRA = ("Fan", "Pentagon")
AXIOMS = "[propext, Classical.choice, Quot.sound]"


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


def check_axioms(module, output):
    audit = {"Audit": ("rules", "reachable", "all_replies", "start_list"),
             "SameStarts": ("pentagon_starts", "same_starts"),
             "Flips": ("triple_iff", "six_lengths", "all_flips", "smallest", "eight")}
    prefix = "Chain."
    if module.endswith("Rule"):
        prefix += module[:-4] + "."
        theorems = ("outcome", "starts_map", "winner")
    else:
        theorems = audit.get(module, ())
    for theorem in theorems:
        if f"'{prefix}{theorem}' depends on axioms: {AXIOMS}" not in output:
            raise SystemExit(f"Unexpected axiom report for {prefix}{theorem}")
    if module == "Flips" and "'Chain.wiring' does not depend on any axioms" not in output:
        raise SystemExit("Missing direct check of the four graphs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    parser.add_argument("--recheck", action="store_true", help="add leanchecker replay")
    parser.add_argument("--negative", action="store_true", help="corrupt one outcome bit")
    parser.add_argument("--jobs", default=2, type=int, help="simultaneous graph builds")
    parser.add_argument("--group", choices=["puzzle", "core", "all"], default="all")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Use at least one job")
    shapes = PUZZLE
    if args.group in {"core", "all"}:
        shapes = CORE + shapes
    if args.group == "all":
        shapes = EXTRA + shapes
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="columns-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for src in (HERE / "lean").glob("*.lean"):
            shutil.copyfile(src, work / src.name)
        tables = Path(tmp) / "tables"
        shutil.copytree(HERE / "tables", tables)
        env = {**os.environ, "LEAN_PATH": str(work)}
        command = [str(lean), "-j2", "-M5200", "-s32768", "-DElab.async=false"]

        def run(module):
            return subprocess.run(
                command + ["-o", module + ".olean", module + ".lean"],
                cwd=work, env=env, check=False, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
            )

        def build(module):
            print("Checking", module, flush=True)
            result = run(module)
            if result.returncode:
                print(result.stdout[-2500:])
                result.check_returncode()
            check_axioms(module, result.stdout)
            if args.recheck:
                subprocess.run([str(checker), "--verbose", module],
                               cwd=work, env=env, check=True)
            print("Verified", module, flush=True)

        def check_shape(shape):
            build(shape)
            build(shape + "Rule")

        for module in BASE:
            build(module)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(check_shape, shapes))
        build("Flips")
        if args.group == "all":
            build("SameStarts")
        if args.negative:
            # Reverse acceptance at row 1, column 1 on the one-column square.
            path = tables / "Square.txt"
            lines = path.read_text(encoding="ascii").splitlines()
            i = 1 + int(lines[1].split()[1])
            row = lines[i].split()
            row[-1] = str(1 - int(row[-1]))
            lines[i] = " ".join(row)
            path.write_text("\n".join(lines) + "\n", encoding="ascii")
            result = run("Square")
            if (not result.returncode or "(kernel) application type mismatch" not in result.stdout
                    or "check_page SquareScan" not in result.stdout):
                print(result.stdout[:1200])
                raise SystemExit("Expected a kernel error on a false outcome")
            print("The kernel rejected the altered outcome.")
    print(f"Lean verified {len(shapes)} column graphs, all widths and the triple change.")


if __name__ == "__main__":
    main()
