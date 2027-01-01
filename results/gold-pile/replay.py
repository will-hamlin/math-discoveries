"""Replay the two-color Sprague-Grundy proofs from source, using Lean 4.33.1 and Std."""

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
LOCAL = "Pairs Distinct Reach Grundy Gold Extreme GoldAudit".split()
AUDIT = set("split_at Split.count Split.score distinct reach formula unique shift upper maximal gold same never all_sizes sample eight high extreme eights".split())
PIN = {
    "Pairs": "2ea1a082cd6e90d6a430d0b784edb16e03642f102b5b876970d50373a44c2f9d",
    "Distinct": "95469940fdea113c534a986e59bdeb6b916e9c6d23d58f4222d17aaf17962497",
    "Reach": "fbfe11093a70b75a4cdbc62ad957400de2e18755ea16ec9f81a2021efab980df",
    "Grundy": "580c415d4c56c66646c6de4b1b7da95940dc66148293de74bf41ebc34bb37724",
    "Gold": "7d7ac2e20ca0e2c8fd31af382633d026a4b4e18b85f950cd49b8bd27677c4ea1",
    "Extreme": "861623e7f25f1c191fb6241d850a6b92510c524ca04113f650504d92b710d366",
    "GoldAudit": "c7ba4d5ffd756a9dff83349979b8ac36b47f0d794df4363c7ef8203a0e5be258"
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
    if module == "GoldAudit":
        reports = re.findall(
            r"'PairGame\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of a wrong gold pile")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="gold-pile-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            src = HERE / "lean" / (mod + ".lean")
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
            path = work / "Gold.lean"
            source = path.read_text(encoding="utf-8")
            needle = "Loss 2 3 (1002,1025) s ↔ s=7"
            wrong = "Loss 2 3 (1002,1025) s ↔ s=8"
            if source.count(needle) != 1:
                raise ValueError("Missing sample gold pile")
            path.write_text(source.replace(needle, wrong), encoding="utf-8")
            bad = run("Gold")
            if not (bad.returncode and "error" in bad.stdout and "omega could not prove" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the wrong gold pile to fail")
            print("Lean rejected the altered gold pile.")
    print("All gold-pile proofs passed.")


if __name__ == "__main__":
    main()
