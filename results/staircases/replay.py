"""Rebuild the proof from source and compare it with the saved statement.

Requires Python 3.10+, Lean 4.33.1 and a built copy of Mathlib for that toolchain.
There is no package installation or network access in this script.
"""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


BASE = Path(__file__).resolve().parent
SRC = BASE / "lean"
PIN = "19d04207cb5ce016867b2648d352b73924eb3a750ca4d653d6fa8cc1441a5b5a"
MANY_PIN = "9281f5a0e9e09d28814be1e28d3b74b9ab91def314c611a945914682a0f60a75"
VERSION = "4.33.1"
MODULES = ("Common", "Goal", "Rows", "Covers", "Growth", "Stable", "Boundary",
           "Shapes", "Corners", "Pairs", "Count", "Result", "StatementAudit", "Audit")
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def text(module):
    return (SRC / (module + ".lean")).read_text("utf-8")


def pin():
    digest = hashlib.sha256(b"math-kit/statement/1\0Conjecture61\0")
    for source, label in [("Goal", "Expected.lean"), ("Common", "Common.lean")]:
        data = text(source).encode("utf-8")
        digest.update(label.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
    if digest.hexdigest() != PIN:
        raise SystemExit("The statement or definitions have changed")
    print("Statement pin", PIN, flush=True)


def pin_many():
    """Recreate the separate files used to freeze the many-diagram statement."""
    source = (BASE / "Many.lean").read_text("utf-8")
    block = source.split("-- Common\n", 1)[1].split("\n\n-- Rows\n", 1)[0]
    common, goal = block.split("\n\ndef AnyNumberOfDiagrams", 1)
    digest = hashlib.sha256(b"math-kit/statement/1\0AnyNumberOfDiagrams\0")
    for label, value in [("Expected.lean", "import Common\n\ndef AnyNumberOfDiagrams" + goal),
                         ("Common.lean", common)]:
        data = (value + "\n").encode("utf-8")
        digest.update(label.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
    if digest.hexdigest() != MANY_PIN:
        raise SystemExit("The general statement or its definitions changed")
    print("General statement pin", MANY_PIN, flush=True)


def combined():
    """The same declarations in one file for readers who prefer a single Lean command."""
    sections = [
        "/- F. B. Lyudogovskiy's Conjecture 6.1, arXiv:2612.35794v1, page 6.\n"
        "   Standalone proof. Lean 4.33.1 with Mathlib. Developed with OpenAI Codex.\n"
        "   The companion package also audits the separate statement and proof. -/",
    ]
    for module in MODULES[:-2]:
        lines = [line for line in text(module).splitlines()
                 if not line.startswith("import ") or line.startswith("import Mathlib.")]
        sections.append("-- " + module + "\n" + "\n".join(lines).strip())
    sections.append("theorem CheckedConjecture61 : Conjecture61 := Stairs.result\n"
                    "#print axioms CheckedConjecture61")
    return "\n\n".join(sections) + "\n"


def get_bin(folder):
    if folder:
        return folder.resolve()
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    local = home / "toolchains" / ("leanprover--lean4---v" + VERSION) / "bin"
    if local.is_dir():
        return local
    found = shutil.which("lean")
    if found:
        return Path(found).parent
    raise SystemExit("Install Lean " + VERSION + " or use --bin PATH_TO_LEAN_BIN")


def paths(folder):
    """Accept a mathlib checkout, or a Lake project."""
    root = folder.resolve()
    dependencies = [root / ".lake" / "packages", root.parent]
    for candidate in (root, root / ".lake" / "packages" / "mathlib"):
        lib = candidate / ".lake" / "build" / "lib" / "lean"
        if (lib / "Mathlib" / "Data" / "Finset" / "Card.olean").is_file():
            result = [lib]
            for base in dependencies:
                if not base.is_dir():
                    continue
                for name in ("aesop", "batteries", "Qq", "proofwidgets", "plausible",
                             "importGraph", "LeanSearchClient", "Cli"):
                    sub = base / name / ".lake" / "build" / "lib" / "lean"
                    if sub.is_dir() and sub not in result:
                        result.append(sub)
            return list(map(str, result))
    return []


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="path to a built mathlib4 or Lake project")
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--single", action="store_true", help="check the two-diagram standalone file")
    mode.add_argument("--many", action="store_true", help="check the arbitrary-diagram theorem")
    parser.add_argument("--recheck", action="store_true", help="also run leanchecker on proof modules")
    args = parser.parse_args()
    if args.many:
        pin_many()
    else:
        pin()
        if (BASE / "Staircases.lean").read_text("utf-8") != combined():
            raise SystemExit("Standalone and modular proofs do not agree")
    folder = get_bin(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = folder / ("lean" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit("Use the matching Lean " + VERSION + " toolchain")
    if args.mathlib:
        libs = paths(args.mathlib)
        if not libs:
            raise SystemExit("No built Mathlib found under --mathlib")
    else:
        libs = paths(BASE)
        if not libs:
            libs = paths(BASE.parent.parent / "formal")
        if not libs:
            libs = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    if not libs:
        raise SystemExit("Use --mathlib, run inside a Lake environment, or follow README.md")

    modules = ("Many",) if args.many else ("Staircases",) if args.single else MODULES
    with tempfile.TemporaryDirectory(prefix="staircase-proof-") as tmp:
        work = Path(tmp)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(work), *libs])}
        for module in modules:
            name = module + ".lean"
            src = BASE if args.single or args.many else SRC
            shutil.copyfile(src / name, work / name)
            print("Checking", module, flush=True)
            cmd = [str(lean), "-j2", "-M3200", "-o", module + ".olean", name]
            r = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            print(r.stdout, end="", flush=True)
            r.check_returncode()
            if module in ("Audit", "Staircases", "Many"):
                theorem = "many_result" if args.many else "CheckedConjecture61"
                if f"'{theorem}' depends on axioms: " + AXIOMS not in r.stdout:
                    raise SystemExit("Unexpected axiom report")
        if args.recheck:
            # Each checker imports Mathlib. One at a time keeps peak memory bounded.
            for module in modules:
                subprocess.run([str(folder / ("leanchecker" + suffix)), "--verbose", module],
                               cwd=work, env=env, check=True)
    print("Verified the theorem for every positive number of diagrams." if args.many
          else "Verified all four parts of Conjecture 6.1.")


if __name__ == "__main__":
    main()
