"""Check the four-row strip theorem with a clean Lean 4.33.1 build."""

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
RULES = "e15d5cd18c85623d27a59d146e15684e29504c040f29021462bcfd1c552aebc2"
MODULES = (
    "Game",
    "Play",
    "Board",
    "Frame",
    "Robust",
    "Glue",
    "Trim",
    "Leaf",
    "Shift",
    "Pad",
    "Lift",
    "Extend",
    "Reduction",
    "Verify",
    "Replay",
    "Library",
    "Short",
    "FourRows",
    "Minimum",
    "Columns",
    "Growth",
    "Interval",
    "ColumnGame",
    "Detector",
    "Invariant",
    "ScanReplay",
    "Scanner",
    "OpenWord",
    "OpeningMap",
    "OpeningCount",
    "Audit",
)
REPORTS = {
    "FourRows": ("Strip.four_rows",),
    "OpeningMap": ("Strip.Scan.every_position", "Strip.Scan.all_openings"),
    "OpeningCount": ("Strip.Scan.eightfold",),
    "Audit": (
        "checkedRules", "checkedFourRows", "checkedOpenings", "checkedMinimum",
        "checkedEveryPosition", "checkedAllOpenings", "checkedEightfold",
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


def corrupt_one_reply(path):
    """Change the first explicit defense to an unavailable cell."""
    lines = path.read_text(encoding="ascii").splitlines()
    i = 1 + int(lines[0])
    case = lines[i].split()
    pos = int(case[0]) + 1
    while case[pos] == "0":
        pos += 1
    case[pos] = str(1 << 150)
    lines[i] = " ".join(case)
    path.write_text("\n".join(lines) + "\n", encoding="ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    parser.add_argument(
        "--recheck", action="store_true", help="also recheck each compiled module"
    )
    parser.add_argument(
        "--negative",
        action="store_true",
        help="also require rejection of an illegal reply and a wrong automaton label",
    )
    args = parser.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION} to reproduce this build")

    with tempfile.TemporaryDirectory(prefix="four-rows-") as tmp:
        work = Path(tmp)
        for module in MODULES:
            name = module + ".lean"
            shutil.copyfile(HERE / "lean" / name, work / name)
        data = (work / "Game.lean").read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(data).hexdigest() != RULES:
            raise SystemExit("The rules or goal differ from the frozen Game.lean")
        proof = work / "strategy.txt"
        shutil.copyfile(HERE / "lean" / "strategy.txt", proof)
        machine = work / "machine.txt"
        shutil.copyfile(HERE / "lean" / "machine.txt", machine)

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
        if args.recheck:
            checker = tools / ("leanchecker" + suffix)
            for module in MODULES:
                subprocess.run(
                    [str(checker), "--verbose", module], check=True, cwd=work, env=env
                )
        if args.negative:
            corrupt_one_reply(proof)
            result = run("Library")
            if (
                not result.returncode
                or "error: (kernel) application type mismatch" not in result.stdout
                or "Strip.next_one Library" not in result.stdout
                or str(1 << 150) not in result.stdout
            ):
                print(result.stdout[:1200])
                raise SystemExit("Expected a kernel error on the first damaged row")
            print("The kernel rejected an illegal reply in row 0.")
            # The letter 1 is the top corner opening on the one-column board.
            lines = machine.read_text(encoding="ascii").splitlines()
            first = int(lines[0].split()[1])
            row = lines[first].split()
            row[-1] = str(1 - int(row[-1]))
            lines[first] = " ".join(row)
            machine.write_text("\n".join(lines) + "\n", encoding="ascii")
            result = run("Scanner")
            if (
                not result.returncode
                or "error: (kernel) application type mismatch" not in result.stdout
                or "check_page FourScan" not in result.stdout
            ):
                print(result.stdout[:1200])
                raise SystemExit("Expected a kernel error on the damaged automaton")
            print("The kernel rejected a wrong outcome in the automaton.")
    print("Lean verified all four-row positions after a legal opening and every opening rule.")


if __name__ == "__main__":
    main()
