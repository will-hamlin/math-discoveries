"""Check the tree, matching and path theorems with a clean Lean 4.33.1 build."""

import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
MODULES = (
    "Seats", "TreeGame", "Targets", "Reply", "TreeSolution", "Corridor", "Starts",
    "Edges", "Reroot", "Pairing", "FreePaths", "MatchTest", "SimplePaths", "Door", "Audit",
)
REPORTS = {
    "Audit": (
        "checkedLoss", "checkedTurns", "checkedOpening", "checkedMatching",
        "checkedStarts", "checkedWinner", "checkedDoor",
    ),
}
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    parser.add_argument(
        "--recheck", action="store_true", help="also recheck each compiled module"
    )
    args = parser.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION} to reproduce this build")

    with tempfile.TemporaryDirectory(prefix="clique-tree-") as tmp:
        work = Path(tmp)
        for module in MODULES:
            name = module + ".lean"
            shutil.copyfile(HERE / "lean" / name, work / name)
        env = {**os.environ, "LEAN_PATH": str(work)}
        command = [str(lean), "-j2", "-M5300", "-s32768", "-DElab.async=false"]

        def run(module):
            return subprocess.run(
                command + ["-o", module + ".olean", module + ".lean"],
                cwd=work,
                check=False,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                encoding="utf-8",
                errors="replace",
            )

        for module in MODULES:
            print("Checking", module, flush=True)
            result = run(module)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            for theorem in REPORTS.get(module, ()):
                if f"'{theorem}' depends on axioms: {AXIOMS}" not in result.stdout:
                    raise SystemExit(f"Unexpected axiom report for {theorem}")
        if "'checkedMove' does not depend on any axioms" not in result.stdout:
            raise SystemExit("Missing audit of the move rule")
        if args.recheck:
            checker = tools / ("leanchecker" + suffix)
            for module in MODULES:
                subprocess.run(
                    [str(checker), "--verbose", module], check=True, cwd=work, env=env
                )
    print("Lean verified all positions, the unique matching criterion and all corridor starts.")


if __name__ == "__main__":
    main()
