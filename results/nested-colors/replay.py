"""Replay the nested quotas and side-pile proofs from source, using Lean 4.33.1 and Std."""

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
SHARED.update(dict.fromkeys(["Choice", "Order"], "pass-length"))
LOCAL = """Goal Clock Choice Order Nested Levels Interlace Pivot Fill Project Duration Shift Spike Rigid Classify Party Side Digits Sample Compression Marked Difference Audit""".split()
AUDIT = set("""law adjacent interlace balance greedy project formula losing no_choice shift_length exposed rigid classify sufficient exact_duration pair_length new_year moves_2027 forced Side.same_rules Side.complete Side.tested Side.good_iff Side.extend Side.good Side.lone Side.counterexample""".split())
PIN = {
    "Goal": "3afe438f64c78a2dea5cfa73ba714747c6eac4bb530dc6b716c20844184bfa2e",
    "Clock": "997098e8b7542f7f6658f58af20b0a78ca9c012a5ff92e8270582f965acd4fcc",
    "Nested": "1c933d73a00e78dd213684fd4d45c19d92a3830d894e578c34302b3d685dee5a",
    "Levels": "567bedcc3f1e1df03952bd283660ddb0107d304beedff8bdaddcf952965d92c6",
    "Duration": "90f943ae3d4cfe5b5aa41605757d3e238ef3df5c44c41516d4009ee870c852b0",
    "Shift": "e4e0ecb2dee409c738784590216696760cc40afab5d8705b2c8d4d3d7b206849",
    "Classify": "e617d6cded4bc5a75fa7e6aa9399d75062080cb42ab14be61f842c81227b2e79",
    "Party": "bdb92b77293dcbf8ef0a0177933b73cb69b3efa522c71974004cd5b51ea7ce6d",
    "Side": "8b2bf621cc495a03af953f2715bf0001b234f580c524abc6acab8d3462ce9187",
    "Difference": "8b876cbd44446bc6267cac437f8e03497cc5475f6ad75336806f409a6c64042d"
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
            r"'Nested\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    with tempfile.TemporaryDirectory(prefix="nested-colors-") as tmp:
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
            path = work / "Party.lean"
            source = path.read_text(encoding="utf-8")
            needle = "Careful (two 1002 1025) n ↔ n=895"
            wrong = "Careful (two 1002 1025) n ↔ n=896"
            if source.count(needle) != 1:
                raise ValueError("Missing sample length")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Party")
            if not (bad.returncode and "error" in bad.stdout and "unsolved goals" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong length to fail")
            print("Lean rejected the altered game length.")
    print("All nested-quota proofs passed.")


if __name__ == "__main__":
    main()
