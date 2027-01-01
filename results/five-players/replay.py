"""Rebuild the five-player proofs in an empty directory with Lean 4.33.1."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from emit import generate

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
SOURCES = {
    "zeckendorf": ["Moves", "Termination"],
    "winner-thresholds": ["Seat", "Rows"],
    "team-bound": ["Team"],
    "team-repair": ["Apart", "Schedule", "Repeats", "Exchange", "Follow", "Growth", "Bounds"],
    "two-allies": ["Pair", "Windows", "Runs", "Majority"],
    "five-players": ["Bridge", "Finite"],
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def binaries(folder):
    if folder:
        return folder.resolve()
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    local = elan / "toolchains" / ("leanprover--lean4---v" + VERSION) / "bin"
    if local.is_dir():
        return local
    if exe := shutil.which("lean"):
        return Path(exe).parent
    raise SystemExit("Supply the Lean toolchain's bin directory with --bin")


def audit(name, text, expected):
    if "sorryAx" in text or "declaration uses `sorry`" in text:
        raise ValueError(f"Unproved declaration in {name}")
    reports = re.findall(r"'Five\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", text)
    found = set()
    for decl, axioms in reports:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - STANDARD
        if extra:
            raise ValueError(f"Unexpected axioms on {decl}: {extra}")
        found.add(decl)
    if expected - found:
        raise ValueError(f"Missing axiom reports for {expected-found}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--recheck", action="store_true", help="replay with leanchecker")
    parser.add_argument("--negative", action="store_true", help="also try a false transition")
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=1)
    args = parser.parse_args()
    tools = binaries(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Expected Lean {VERSION}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="five-players-") as folder:
        work = Path(folder)
        env = {**os.environ, "LEAN_PATH": str(work), "LEAN_NUM_THREADS": "2"}

        def invoke(module):
            return subprocess.run(
                [str(lean), "-j2", "-M5800", "-s65536", "-DElab.async=false",
                 "-o", module+".olean", module+".lean"],
                cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", errors="replace", check=False,
            )

        def build(module):
            result = invoke(module)
            if result.returncode:
                print(result.stdout[-2200:])
                result.check_returncode()
            expected = {"two_lose", "three_win", "last_exception", "sharp", "never35"} if module == "Final" else set()
            if module.startswith("Case"):
                expected.add(module)
                if module.endswith("34"):
                    expected.add("Lower"+module[4])
            audit(module, result.stdout, expected)
            if args.recheck:
                subprocess.run([str(checker), "--verbose", module], cwd=work,
                               env=env, check=True)
            if module == "Final":
                print(result.stdout, end="")
            print("Verified", module, flush=True)

        names = generate(work)
        if len(names) != 30 or len(set(names)) != 30:
            raise ValueError("Expected 30 distinct cases")
        for source, modules in SOURCES.items():
            for mod in modules:
                src = HERE.parent / source / "lean" / (mod+".lean")
                shutil.copyfile(src, work / src.name)
                build(mod)
        # Start larger cases first. Only independent files run together.
        names.sort(key=lambda m: (work / (m+".lean")).stat().st_size, reverse=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(build, names))
        shutil.copyfile(HERE / "lean" / "Final.lean", work / "Final.lean")
        build("Final")
        if args.negative:
            text = (work / "Case114.lean").read_text(encoding="utf-8")
            before = "(.cons (split 0) [9,1]"
            if text.count(before) != 1:
                raise ValueError("Missing control transition")
            (work / "Changed.lean").write_text(
                text.replace(before, "(.cons (split 0) [9,2]"), encoding="utf-8")
            bad = invoke("Changed")
            if not (bad.returncode and "Changed.lean" in bad.stdout and "error" in bad.stdout):
                raise ValueError("Expected rejection of the extra two")
            print("Lean rejected the altered transition.")
    print("Verified the three sharp cutoffs and the seats 3 and 5 theorem.")


if __name__ == "__main__":
    main()
