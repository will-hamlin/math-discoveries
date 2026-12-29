"""Generate the strategy in a temporary directory and verify it with Lean 4.33.1."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from prepare import prepare

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
RULES = "3ae23186dc5bba276bc6ecdae325ae51d26082c151b5c5795e405557e6b57ab8"
SHAPES = "40ba69dfe514377e5033829d4ef8d2c68bb50ac1ba03629e2bc4b258c2270a11"
MODULES = ("Game", "Geometry", "Choices", "Hidden", "Symmetry", "Lanes",
           "Batches", "Replay", "Table", "Result", "Puzzle", "Pattern",
           "Classification", "Audit")
REPORTS = {
    "Table": ("CubeSix.after_three", "CubeSix.other_moves"),
    "Result": ("CubeSix.third_move", "CubeSix.first_player"),
    "Puzzle": ("CubeSix.exactly_fifteen",),
    "Classification": ("CubeSix.all_third_moves",),
    "Audit": ("checkedCube", "checkedStrategy", "checkedPuzzle", "checkedClassification"),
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
    """Erase one nonempty answer in the first batch of the first row."""
    data = bytearray(path.read_bytes())
    _, _, _, _, size, pool = struct.unpack_from("<6Q", data)
    offset = 6 * 8
    for _ in range(pool):
        length = struct.unpack_from("<Q", data, offset + 16)[0]
        offset += 8 * (3 + length)
    count = struct.unpack_from("<Q", data, offset)[0]
    offset += 8 * (1 + count)
    for i in range(1 << size):
        if struct.unpack_from("<Q", data, offset + 16 * i)[0]:
            struct.pack_into("<Q", data, offset + 16 * i, 0)
            path.write_bytes(data)
            return
    raise ValueError("First proof batch unexpectedly contains no moves")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    parser.add_argument("--recheck", action="store_true", help="also recheck each compiled module")
    parser.add_argument("--negative", action="store_true", help="also require rejection of a missing reply")
    args = parser.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION} to reproduce this build")

    with tempfile.TemporaryDirectory(prefix="cube-six-") as tmp:
        work = Path(tmp)
        for module in MODULES:
            name = module + ".lean"
            shutil.copyfile(HERE / "lean" / name, work / name)
        for name, digest in (("Game.lean", RULES), ("Choices.lean", SHAPES)):
            data = (work / name).read_bytes().replace(b"\r\n", b"\n")
            if hashlib.sha256(data).hexdigest() != digest:
                raise SystemExit(f"The rules or goals differ from the frozen {name}")
        proof = work / "proof.bin"
        with proof.open("xb") as stream:
            prepare(stream)

        env = {**os.environ, "LEAN_PATH": str(work)}
        command = [str(lean), "-j2", "-M5300", "-s32768", "-DElab.async=false"]

        def run(module):
            return subprocess.run(command + ["-o", module + ".olean", module + ".lean"],
                                  cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")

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
                subprocess.run([str(checker), "--verbose", module], check=True,
                               cwd=work, env=env)
        if args.negative:
            corrupt_one_reply(proof)
            result = run("Table")
            if not result.returncode or "error" not in result.stdout or "Strategy.r1" not in result.stdout:
                print(result.stdout[:1200])
                raise SystemExit("Expected a kernel error on the first damaged row")
            print("The kernel rejected a missing reply in row 1.")
    print("Lean verified every opening, the puzzle and the complete third-turn rule on Q6.")


if __name__ == "__main__":
    main()
