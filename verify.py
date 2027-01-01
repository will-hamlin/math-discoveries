"""Run all reproducible checks from any working directory."""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
FORMAL = ROOT / "formal"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {
    "Seven": {
        "counterexample",
        "two_profiles",
        "sizeCount_profile",
        "only_connectivity_increase",
        "profiles",
        "index_check",
    },
    "Zykov": {
        "transport",
        "cuts_of_covered",
        "cuts_of_hall",
        "integral_factor",
        "distribute",
        "low_endpoint",
        "dense_endpoint",
        "columns",
        "two_parts",
        "pentagon_triangles",
        "triangle_bound",
        "sufficient",
        "necessary",
        "feasible_iff",
        "question_6_3",
        "normalized_question",
        "feasible_graph_iff",
        "Copy.isomorphism",
        "galvin_marmorino",
        "graph_criteria",
    },
}
EXPECTED = {
    name: {f"{name}.{theorem}" for theorem in theorems}
    for name, theorems in THEOREMS.items()
}
EXPECTED["Cazenave"] = {
    "BridgeRadius.answered",
    "RankBounds.answered",
    "RankBounds.corrected",
    "RankBounds.sharp_at_each_rank",
    "RankBounds.gap_threshold",
    "RankBounds.quadratic_deficit",
    "RankBounds.sharp_quadratic",
    "RankBounds.lap_equality",
    "RankBounds.adj_equality",
    "RankBounds.quadratic_equality",
    "RankBounds.gap_lower",
    "RandicGap.Removal.answered",
    "CliqueTails.answered",
    "RadiusGap.answered",
    "DiameterGap.answered",
    "DiameterGap.degree_answered",
}


def notes():
    """Skip hidden directories, in particular the entire mathlib checkout."""
    for directory, folders, files in os.walk(ROOT):
        folders[:] = [name for name in folders if not name.startswith(".")]
        for name in files:
            if name.endswith(".md"):
                yield Path(directory) / name


def check_links():
    """Check inline relative links and the simple heading anchors used in the notes."""
    count = 0
    for doc in notes():
        for href in re.findall(r"\]\(([^)\s]+)\)", doc.read_text(encoding="utf-8")):
            url = urlsplit(href)
            if url.scheme in {"http", "https"}:
                continue
            path = (doc.parent / unquote(url.path)).resolve() if url.path else doc
            if path.is_dir():
                path /= "README.md"
            if (
                url.scheme
                or url.netloc
                or not path.is_relative_to(ROOT)
                or not path.is_file()
            ):
                raise ValueError(f"{doc.name}: broken local link {href}")
            if url.fragment:
                headings = re.findall(
                    r"^#+ (.+)$", path.read_text(encoding="utf-8"), re.MULTILINE
                )
                anchors = {
                    re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                    for h in headings
                }
                if unquote(url.fragment) not in anchors:
                    raise ValueError(f"{doc.name}: unknown anchor {href}")
            count += 1
    print(f"{count} local links checked.", flush=True)


def audit_output(name, output):
    """Require a printed axiom report for each result named in EXPECTED."""
    reports = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        output,
    )
    expected = set(EXPECTED[name])
    for decl, names in reports:
        axioms = {a.strip() for a in names.split(",") if a.strip()}
        if extra := axioms - ALLOWED:
            raise ValueError(f"Unexpected axiom(s) for {decl}: {sorted(extra)}")
        expected.discard(decl)
    if expected:
        raise ValueError(f"Missing axiom checks for {sorted(expected)}")


def check_lean():
    pinned = (
        (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    )
    version = subprocess.check_output(["lean", "--version"], cwd=LEAN, text=True)
    print(version.strip(), flush=True)
    if f"version {pinned}," not in version:
        raise ValueError(f"Expected Lean {pinned}")
    check_report(
        "Seven",
        ["lean", "-s", "65536", "-M", "6500", "-j", "1", "Discoveries/Seven.lean"],
        LEAN,
    )


def check_report(name, command, cwd):
    result = subprocess.run(
        command,
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        check=False,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    audit_output(name, result.stdout)


def check_zykov():
    subprocess.run(["lake", "build", "Zykov"], cwd=FORMAL, check=True)
    check_report("Zykov", ["lake", "env", "lean", "Audit.lean"], FORMAL)


def check_cazenave():
    subprocess.run(["lake", "build", "Cazenave"], cwd=FORMAL, check=True)
    check_report("Cazenave", ["lake", "env", "lean", "CazenaveAudit.lean"], FORMAL)


def check_replay(name, *options):
    """Run a result's own Lean build, which audits its statement and axioms."""
    script = ROOT / "results" / name / "replay.py"
    subprocess.run([sys.executable, "-B", str(script), *options], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean", action="store_true", help="also check the seven-vertex Lean proof"
    )
    parser.add_argument(
        "--zykov", action="store_true", help="build and audit the mathlib project"
    )
    parser.add_argument(
        "--linkstones", action="store_true", help="build the LinkStones Lean proofs"
    )
    parser.add_argument(
        "--cube-six", action="store_true", help="build and recheck the Q6 LinkStones proof"
    )
    parser.add_argument(
        "--four-rows", action="store_true", help="build and recheck four-row LinkStones"
    )
    parser.add_argument(
        "--clique-tree", action="store_true", help="build and recheck the room pairing theorem"
    )
    parser.add_argument(
        "--columns", action="store_true", help="build and recheck twelve LinkStones strips"
    )
    parser.add_argument(
        "--rings", action="store_true", help="build and recheck the LinkStones ring proofs"
    )
    parser.add_argument(
        "--circular", action="store_true", help="build and recheck three circular LinkStones rows"
    )
    parser.add_argument(
        "--star-kayles", action="store_true", help="check Star Kayles winners and fixed values"
    )
    parser.add_argument(
        "--blue-pins", action="store_true", help="check Blue Pins and the exchange variant"
    )
    parser.add_argument(
        "--spokes", action="store_true", help="check growing spokes and all winning cuts on two stars"
    )
    parser.add_argument(
        "--tree-values", action="store_true", help="check LinkStones tree values, sharp bound and one-leaf puzzle"
    )
    parser.add_argument(
        "--linear-values", action="store_true", help="check the six-dot puzzle, linear construction and tree bounds"
    )
    parser.add_argument(
        "--thin-trees", action="store_true", help="check the doubling arms, chain theorem and degree-three spectrum"
    )
    parser.add_argument(
        "--hidden-values", action="store_true", help="check the card puzzle, erasure criteria and exact value formulas"
    )
    parser.add_argument(
        "--wide-trees", action="store_true", help="check the protected opening and degree lemmas"
    )
    parser.add_argument(
        "--three-piles", action="store_true", help="check every Slow Nim three-pile value and the six-coin challenge"
    )
    parser.add_argument(
        "--pile-codes", action="store_true", help="check the Pascal counts, the one-short theorem and the twelve-pile puzzle"
    )
    parser.add_argument(
        "--four-pile-exception", action="store_true", help="verify the two four-pile counterexamples and the larger families"
    )
    parser.add_argument(
        "--auxiliary-nim", action="store_true", help="verify the Auxiliary Nim boundary and its sharp threshold"
    )
    parser.add_argument(
        "--setnim-covers", action="store_true", help="verify the sharp SetNim cutoff and the family of examples"
    )
    parser.add_argument(
        "--setnim-boundary", action="store_true", help="verify the translation and uniqueness criteria for SetNim"
    )
    parser.add_argument(
        "--six-piles", action="store_true", help="verify the exact slow Nim conjecture and all sorted additions"
    )
    parser.add_argument(
        "--nim-transfer", action="store_true", help="verify the compressed table and four-pile characterization"
    )
    parser.add_argument(
        "--many-heaps", action="store_true", help="verify the uniform period and cutoff for any list of heaps"
    )
    parser.add_argument(
        "--one-stone", action="store_true", help="verify kernel selection, the binary formula and both counterexamples"
    )
    parser.add_argument(
        "--seven-piles", action="store_true", help="verify the large-pile bound, classification and seven-pile puzzle"
    )
    parser.add_argument(
        "--shortest-play", action="store_true", help="verify the game length classification, shift theorem and 17-counter puzzle"
    )
    parser.add_argument(
        "--girth-seven", action="store_true", help="check the girth conjecture and its unique exception with WELL_VE_PROJECT"
    )
    parser.add_argument(
        "--zeckendorf", action="store_true", help="verify longest plays and split stabilization for all c and k"
    )
    parser.add_argument(
        "--tribonacci", action="store_true", help="verify the Tribonacci conjecture and the interval theorem"
    )
    parser.add_argument(
        "--pass-length", action="store_true", help="verify both period theorems, sharpness and the million-turn puzzle"
    )
    parser.add_argument(
        "--branches", action="store_true", help="check labeled Zeckendorf longest plays and the exact exception"
    )
    parser.add_argument(
        "--no-split", action="store_true", help="verify both strategy trees and the period-eight winner"
    )
    parser.add_argument(
        "--combine-constant", action="store_true", help="verify the finite enclosures, adjoint identity and worst-case digits"
    )
    parser.add_argument(
        "--variable-game", action="store_true", help="verify optimal policies and attainable lengths for arbitrary positive coefficients"
    )
    parser.add_argument(
        "--digit-laws", action="store_true", help="verify weighted digit counts, gap formulas and the one-third bound"
    )
    parser.add_argument(
        "--more-piles", action="store_true", help="verify the general cap formula, sharp thresholds and the extra pile puzzle"
    )
    parser.add_argument(
        "--all-starts", action="store_true", help="verify the two-player outcome and forced winning strategy for all unit starts"
    )
    parser.add_argument(
        "--winner-thresholds", action="store_true", help="verify every two-player winner and the optimal uniform Zeckendorf thresholds"
    )
    parser.add_argument(
        "--diagonal-period", action="store_true", help="verify the counterexample to Problem 58 and the exact periods on diagonals"
    )
    parser.add_argument(
        "--multiplayer", action="store_true", help="verify every multiplayer forcing seat and the sharp cutoff for p >= c+2"
    )
    parser.add_argument(
        "--team-bound", action="store_true", help="verify counterexamples to the printed equal-team bound, including an unbounded family"
    )
    parser.add_argument(
        "--nested-colors", action="store_true", help="verify the nested color formula, addition criterion and side-pile counterexample"
    )
    parser.add_argument(
        "--team-repair", action="store_true", help="verify the corrected bound for equal blocks of consecutive players"
    )
    parser.add_argument(
        "--gold-pile", action="store_true", help="verify the full two-color nim-value formula and the sharp maximum"
    )
    parser.add_argument(
        "--two-allies", action="store_true", help="verify large starts for every placement of two opposing seats"
    )
    parser.add_argument(
        "--five-players", action="store_true", help="verify all three sharp five-player thresholds"
    )
    parser.add_argument(
        "--height-test", action="store_true", help="check the sharp finite box theorem for vector subtraction"
    )
    parser.add_argument(
        "--all-piles", action="store_true", help="verify all minimum lists for simultaneous bounded removals"
    )
    parser.add_argument(
        "--chomp", action="store_true", help="verify the four-row Chomp extension bounds"
    )
    parser.add_argument(
        "--chomp-growth", action="store_true", help="verify the three-row Chomp growth bounds (mathlib)"
    )
    parser.add_argument(
        "--eleven", action="store_true", help="verify the eleven losing shapes in three-row Chomp"
    )
    parser.add_argument(
        "--hidden-rows", action="store_true", help="verify uniform Chomp bounds and hidden rows (mathlib)"
    )
    parser.add_argument(
        "--eight", action="store_true", help="verify the sharp additive period bound (mathlib)"
    )
    parser.add_argument(
        "--chomp-periods", action="store_true", help="verify Chomp period and onset bounds (mathlib)"
    )
    parser.add_argument(
        "--two-chains", action="store_true", help="verify the uncomputable start bound (mathlib)"
    )
    parser.add_argument(
        "--staircases", action="store_true", help="build the staircase proofs (mathlib)"
    )
    parser.add_argument(
        "--cazenave", action="store_true", help="build the Randić index proofs (mathlib)"
    )
    args = parser.parse_args()
    check_links()
    scripts = sorted((ROOT / "results").glob("*/verify.py"))
    if not scripts:
        raise ValueError("No result verifiers found")
    for script in scripts:
        print(f"Checking {script.parent.name}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], cwd=ROOT, check=True)
    if args.lean:
        check_lean()
    if args.zykov:
        check_zykov()
    if args.linkstones:
        check_replay("linkstones")
    if args.cube_six:
        check_replay("cube-six", "--recheck", "--negative")
    if args.four_rows:
        check_replay("four-rows", "--recheck", "--negative")
    if args.clique_tree:
        check_replay("clique-tree", "--recheck")
    if args.columns:
        check_replay("columns", "--recheck", "--negative")
    if args.rings:
        check_replay("rings", "--recheck", "--negative")
    if args.circular:
        check_replay("circular", "--recheck", "--negative")
    if args.star_kayles:
        check_replay("star-kayles", "--recheck", "--negative")
    if args.blue_pins:
        check_replay("blue-pins", "--recheck", "--negative")
    if args.spokes:
        check_replay("spokes", "--recheck", "--negative")
    if args.tree_values:
        check_replay("tree-values", "--recheck", "--negative")
    if args.linear_values:
        check_replay("linear-values", "--recheck", "--negative")
    if args.thin_trees:
        check_replay("thin-trees", "--recheck", "--negative")
    if args.hidden_values:
        check_replay("hidden-values", "--recheck", "--negative")
    if args.wide_trees:
        check_replay("wide-trees", "--recheck", "--negative")
    if args.three_piles:
        check_replay("three-piles", "--recheck", "--negative")
    if args.pile_codes:
        check_replay("pile-codes", "--recheck", "--negative")
    if args.four_pile_exception:
        check_replay("four-pile-exception", "--recheck", "--negative")
    if args.auxiliary_nim:
        check_replay("auxiliary-nim", "--recheck", "--negative")
    if args.setnim_covers:
        check_replay("setnim-covers", "--recheck", "--negative")
    if args.setnim_boundary:
        check_replay("setnim-boundary", "--recheck", "--negative")
    if args.six_piles:
        check_replay("six-piles", "--recheck", "--negative")
    if args.nim_transfer:
        check_replay("nim-transfer", "--recheck", "--negative")
    if args.many_heaps:
        check_replay("many-heaps", "--recheck", "--negative")
    if args.one_stone:
        check_replay("one-stone", "--recheck", "--negative")
    if args.seven_piles:
        check_replay("seven-piles", "--recheck", "--negative")
    if args.shortest_play:
        check_replay("shortest-play", "--recheck", "--negative")
    if args.girth_seven:
        check_replay("girth-seven", "--recheck", "--negative")
    if args.zeckendorf:
        check_replay("zeckendorf", "--recheck", "--negative")
    if args.tribonacci:
        check_replay("tribonacci", "--recheck", "--negative")
    if args.pass_length:
        check_replay("pass-length", "--recheck", "--negative")
    if args.branches:
        check_replay("branches", "--recheck", "--negative")
    if args.no_split:
        check_replay("no-split", "--recheck", "--negative")
    if args.combine_constant:
        check_replay("combine-constant", "--recheck", "--negative")
    if args.variable_game:
        check_replay("variable-game", "--recheck", "--negative")
    if args.digit_laws:
        check_replay("digit-laws", "--recheck", "--negative")
    if args.more_piles:
        check_replay("more-piles", "--recheck", "--negative")
    if args.all_starts:
        check_replay("all-starts", "--recheck", "--negative")
    if args.winner_thresholds:
        check_replay("winner-thresholds", "--recheck", "--negative")
    if args.diagonal_period:
        check_replay("diagonal-period", "--recheck", "--negative")
    if args.multiplayer:
        check_replay("multiplayer", "--recheck", "--negative")
    if args.team_bound:
        check_replay("team-bound", "--recheck", "--negative")
    if args.nested_colors:
        check_replay("nested-colors", "--recheck", "--negative")
    if args.team_repair:
        check_replay("team-repair", "--recheck", "--negative")
    if args.gold_pile:
        check_replay("gold-pile", "--recheck", "--negative")
    if args.two_allies:
        check_replay("two-allies", "--recheck", "--negative")
    if args.five_players:
        check_replay("five-players", "--recheck", "--negative")
    if args.height_test:
        check_replay("height-test", "--recheck", "--negative")
    if args.all_piles:
        check_replay("all-piles", "--recheck", "--negative")
    if args.chomp:
        check_replay("chomp", "--recheck", "--negative")
    if args.chomp_growth:
        check_replay("chomp-growth", "--recheck", "--negative")
    if args.eleven:
        check_replay("eleven", "--recheck", "--negative")
    if args.hidden_rows:
        check_replay("hidden-rows", "--recheck", "--negative")
    if args.eight:
        check_replay("eight", "--recheck", "--negative")
    if args.chomp_periods:
        check_replay("chomp-periods", "--recheck", "--negative")
    if args.two_chains:
        check_replay("two-chains", "--recheck", "--negative")
    if args.staircases:
        check_replay("staircases", "--many")
        check_replay("staircases")
    if args.cazenave:
        check_cazenave()
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
