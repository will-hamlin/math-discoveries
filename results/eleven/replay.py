"""Replay the eleven-board Chomp proofs from source, using Lean 4.33.1 and Std."""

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
SHARED = "Game Finite Opening".split()
LOCAL = SHARED + "FiniteTable Envelope Table41 Ten Eleven Audit".split()
AUDIT = {
    "losing_iff",
    "cover",
    "freeze",
    "row_distinct",
    "Gate.table_sound",
    "Gate.envelope",
    "Gate.extend",
    "Gate.certified41",
    "Gate.cert",
    "Gate.ten",
    "Gate.diagonal",
    "Gate.cutoff",
    "Gate.wide",
    "Gate.top_bound",
    "Gate.border_examples",
    "Gate.affine",
    "Gate.size",
    "Gate.classification",
    "Gate.exactly_eleven",
    "Gate.sharp",
}
PIN = {
    "Game": "b3544f0f55da72d52ccd9d0f1bd6a0759d8672d75cae1d22d936e6c3fab50bb1",
    "Finite": "dc567efc71ca99a1ca75dd5da8b8e697c3d429d7c25aa59053ebce58e044c060",
    "Opening": "5e756de0dd22f2f481ba70cc29d64df0ce8bfa487ac9e12a17afa5c593a45b63",
    "FiniteTable": "f2c80c3979b011fd9057f63b60f22259552ab0bed32f730f2c662eeab7678055",
    "Envelope": "e88904cbc85b78011b736064b9e9e6b158e38238e127063d12a6de38bc0e49f2",
    "Table41": "352f1710d51349ef2c7c296ddd80e5a6281b1bcc87aac60b3f2e29c17e4a52e7",
    "Ten": "a8df3c4ecb6972bf428227f289c0a6d63b460ce041609ed47dc31eafd2856e9a",
    "Eleven": "06f39c2e00ee68072c4cd74a39901021f20f3bcf353244d2e0d9228907fae1f2",
    "Audit": "b5f23bfd0b9cf314e758f1a8a37e692db2b9321d8a1d544da4369322064b07e8"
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
            r"'Chomp\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--negative", action="store_true", help="require rejection of an altered conclusion")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="top-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            folder = HERE.parent / "chomp-growth" if mod in SHARED else HERE
            src = folder / "lean" / (mod + ".lean")
            if mod not in PIN:
                raise ValueError(f"Missing digest for {mod}")
            else:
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
            path = work / "Altered.lean"
            path.write_text(
                "import Ten\n"
                "example (q : Nat) (h : 37 ≤ q) : Chomp.D q + 11 ≤ 2*q := "
                "Chomp.Gate.diagonal q h\n",
                encoding="utf-8",
            )
            bad = run("Altered")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered proof to be rejected")
            print("Lean rejected the use of the proof with an altered conclusion.")
    print("All eleven-board Chomp proofs passed.")


if __name__ == "__main__":
    main()
