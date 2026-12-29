"""Replay the Star Kayles proof from source, using Lean 4.33.1 and Std."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.33.1"
BASE = ("Play", "Lift", "Test", "Data", "Winner", "Six", "FiftyEight",
        "Memory", "Window", "Fixed", "Grundy", "Consequences", "Least", "Checks")
AUDIT = {"actual_loss", "complete", "every_star", "unique_spokes", "only_six",
         "six_period", "at_58", "fifteen", "count", "sequence", "start_large",
         "small_full", "exact_rows", "occurrences", "remaining", "Fixed.truncated",
         "Fixed.winners"}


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
            r"'StarKayles\.([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--recheck", action="store_true", help="add leanchecker replay")
    cli.add_argument("--negative", action="store_true", help="require rejection of a false table entry")
    args = cli.parse_args()
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="star-kayles-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for src in (HERE / "lean").glob("*.lean"):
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

        def series(order):
            for module in order:
                build(module)

        series(BASE)
        if not args.logic:
            series(("Rows", "Audit"))
        if args.negative:
            # Alter the value of the one-edge path, at bit position six.
            data = work / "Data.lean"
            source = data.read_text(encoding="utf-8")
            token = re.search(r"\| 0 => 0x([0-9a-f]+)", source)
            word = int(token.group(1), 16)
            assert word >> 6 & 63 == 1
            changed = source[:token.start(1)] + format(word ^ 64, "x") + source[token.end(1):]
            data.write_text(changed, encoding="utf-8")
            run("Data").check_returncode()
            run("Checks").check_returncode()
            bad = run("Rows")
            if not (bad.returncode and "(kernel) application type mismatch" in bad.stdout
                    and "join_run" in bad.stdout):
                print(bad.stdout[:1600])
                raise SystemExit("Expected a kernel error at the altered path value")
            print("The kernel rejected the altered table.")
    if args.logic:
        print("General and conditional results passed. Omit --logic for the row checks.")
    else:
        print("All Star Kayles proofs passed.")


if __name__ == "__main__":
    main()
