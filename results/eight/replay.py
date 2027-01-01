"""Replay the Sharp bounds for additive periods proof with Lean and mathlib 4.33.1."""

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
LOCAL = "Queue Plateau Routing Pairs Forever Orders Seed Window Profiles Packing Strict Upper Tracks Schedule Rules Markers Rotation Transpose Optimal Eight Sixty Audit".split()
SOURCE = {}
AUDIT = set([
    "Mex.Eight.forces_eight",
    "Mex.Eight.forces_only",
    "Mex.Eight.extremes",
    "Mex.Eight.extreme",
    "Mex.Eight.left",
    "Mex.Eight.right",
    "Mex.Eight.mex",
    "Mex.Eight.period",
    "Mex.Eight.least",
    "Mex.Eight.printed",
    "Mex.Eight.three_parts",
    "Mex.Eight.failure",
    "Mex.Eight.seed",
    "Mex.Stream.grow",
    "Mex.Stream.clean_of_eq",
    "Mex.Stream.plateau",
    "Mex.Stream.route",
    "Mex.Stream.block",
    "Mex.Stream.witness",
    "Mex.Stream.forever",
    "Mex.Stream.periodic",
    "Mex.Nim.fresh_low",
    "Mex.Nim.history_high",
    "Mex.Nim.weight",
    "Mex.Nim.periodic",
    "Mex.Profiles.fit",
    "Mex.Profiles.spare",
    "Mex.Stream.corrected",
    "Mex.Nim.corrected",
    "Mex.Plan.build",
    "Mex.Plan.mandatory",
    "Mex.Nim.pull_back",
    "Mex.Rotation.mandatory",
    "Mex.attain",
    "Mex.chosen",
    "Mex.max_factor",
    "Mex.Nim.upper",
    "Mex.optimal",
    "Mex.Eight.within",
    "Mex.Eight.sixty",
    "Mex.Eight.reaches"
])
PIN = {
    "Queue": "d24ae15c90718767778d7d22f5b4b56ef0dd216f31ffcb8aab217a4c9ad0654f",
    "Plateau": "9b5c7465e72ac674a44882d38210a950dffcaf30e0ff47757d95dc16693eaf53",
    "Routing": "78cbb5cd02a2a01087027a0ce69309cd2d69339cd44e8cf347a022709ca52582",
    "Pairs": "43dd357542c862b372720d22e7e5e23eeb7d84d3d8de90f167e7e99a5605f5e2",
    "Forever": "7c4b3a084fc8ea556da62ffd424bafa547c01d0bcc9b4268973056f4f200a6c7",
    "Orders": "29e5dcf19c9ea03441c836b1689a230b40d34e71be150111555ae2f2a1cd5888",
    "Seed": "9a5db42eed71ab90f069091176feea89450d0f713870c76a5045fc2bb9b7f2ff",
    "Window": "67061e4b2d6c00bea1a30dddfb8fe2e73160771afd4d1d3b6ca548e9e7700ca8",
    "Profiles": "6569e4cbcfddc6b78a09cef98956c18585bf9c408faea1c5033cfabf5594b36f",
    "Packing": "29fb4d7416eab62afe7cbc1a79b7fd8fb65fd12d570fd738fae3453709382689",
    "Strict": "46c7a0545279337449d9e1f1cb78f5ab531cf808659bed8191c9974dfd228121",
    "Upper": "0287b54086bf1786d21886a47ee6e57a85ce988e27582c14ad721c6b2fdefb1c",
    "Tracks": "e984355c2a48a959f8a773bac55479ca93196f08f628d0b8c09fabaa78b71a13",
    "Schedule": "248280b7261167addb305737b8e14a630b5169f79e8824145dc4171783a2b194",
    "Rules": "05adf11dfc549e75bfd6ed3dae38a8cf582233b7d4f8224cbd8bbe6921785c25",
    "Markers": "61891fd6c92a81da69be9961334d07fbea0840972d8fa10d2edf427b19a9cd38",
    "Rotation": "e9a1f57d7857345bf835c9628553269022178eb20d03e67b2d538fecc86a423f",
    "Transpose": "5144abf0a2ae5a4e82f0cfe1870ee85f42a96797c3fdecae81465dea3141e202",
    "Optimal": "5a9c1b0fcfa71680cf626f52bf28f22271db0ea7deaac9ee5ad314ca132e62fb",
    "Eight": "b9d5c7c11459098641b9ce10388b0a9c7065294c5efb7ad95ec374d4435007e7",
    "Sixty": "7f515bf314e5315b5e8e3cfed75146c16fb1aa36b1daabec753d8dc4a344debf",
    "Audit": "452aa6501bfc468076b3ed186cbe8f255afcd816f5d07f73237abc00097f7c1a"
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
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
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
    cli.add_argument("--packages", type=Path, default=os.environ.get("CHOMP_PACKAGES"),
                     help="directory containing compiled mathlib and its packages")
    args = cli.parse_args()
    packages = (args.packages or (HERE.parent.parent / "formal/.lake/packages")).resolve()
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Run lake exe cache get in formal/ or supply --packages")
    paths = [str(p) for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    tools = tool_directory(args.bin)
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    checker = tools / ("leanchecker" + suffix)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use Lean {VERSION}")
    with tempfile.TemporaryDirectory(prefix="eight-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        for mod in LOCAL:
            folder = HERE.parent / SOURCE[mod] if mod in SOURCE else HERE
            src = folder / "lean" / (mod + ".lean")
            if mod not in PIN:
                raise ValueError(f"Missing digest for {mod}")
            actual = hashlib.sha256(src.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            if actual != PIN[mod]:
                raise ValueError(f"Statement mismatch in {src.name}: {actual}")
            shutil.copyfile(src, work / src.name)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(work), *paths]),
               "LEAN_NUM_THREADS": "2"}
        command = [str(lean), "-j2", "-M4200", "-s65536", "-DElab.async=false"]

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
            path.write_text("import Sixty\nexample : Mex.sharp 14 3 = 42 := Mex.Eight.sixty\n", encoding="utf-8")
            bad = run("Altered")
            if not (bad.returncode and "type mismatch" in bad.stdout.lower()):
                print(bad.stdout[-1200:])
                raise SystemExit("Expected the altered proof to be rejected")
            print("Lean rejected the altered conclusion.")
    print("Sharp bounds for additive periods proof passed.")


if __name__ == "__main__":
    main()
