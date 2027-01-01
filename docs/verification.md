# Verification

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Prior work](prior-work.md) · [Counter games](counter-games-priority.md)

A ✅ refers to the main statement listed in the catalogue. Additional consequences are identified separately. The Python checks are independent of the Lean computations. All commands below start at the repository root.

```sh
python -B verify.py
python -B verify.py --lean
```

Use Python 3.10 or newer. For the second command, install [Elan](https://github.com/leanprover/elan) and the version in [lean/lean-toolchain](../lean/lean-toolchain). Elan can fetch that version on first use. No mathlib dependency or graph database is needed. The script stops on failed checks, unexpected Lean axioms, or broken local Markdown links.

## Vertex reliability

[Seven.lean](../lean/Discoveries/Seven.lean) represents an undirected labeled graph by 21 Boolean entries, one per unordered pair. Vertices 0 through 6 correspond to A, B, C, 1, 2, 3, 4. A nonempty set is connected exactly when every partition into two nonempty sides has a crossing edge. The definition `robust g k` asks for connectivity after deleting fewer than `k` vertices.

| Declaration | What to inspect |
| --- | --- |
| `index_check` and `covers` | Every unordered pair has a distinct index, all 128 sets are counted, and every 21-bit graph occurs. |
| `base` and `moves` | The starting graph has ten edges and minimum degree two. Both insertions are valid. The scores are 101 and 99, and the cuts have sizes 2 and 3. |
| `only_connectivity_increase` | Exactly one insertion survives every pair of vertex deletions. |
| `universal_maximum` and `two_profiles` | With eleven edges the score is at most 101, and the connected-set counts are bounded coordinatewise by a single one of the two displayed rows. |
| `counterexample` | The same starting graph satisfies the premise of the published implication and violates the conclusion at one half. |

At ½ each of the 128 subsets has equal probability, so score divided by 128 is precisely reliability. The cut definition and the uniform distribution are the translations between the finite statements and the paper. [The independent census](../results/vertex-reliability/census.py) instead grows connected sets by flood fill and groups labeled graphs by degree sequence. [The Python verifier](../results/vertex-reliability/verify.py) checks the multiplicities and repeats the count for the witness by growing sets from singletons.

Lean checks the proof terms with its kernel. The verification script audits the named declarations using `#print axioms`. The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. Axiom inspection alone cannot tell whether a formal statement matches its source. The correspondence above is part of the check.

## Induced unions of cliques

The [mathlib project](../formal/) proves the full implication for all natural numbers $`n,d,a`$. After [fetching the cache](../formal/README.md), run `python -B verify.py --zykov`. Use `--lean --zykov` together to build and audit both proofs.

| Declaration | What to inspect |
| --- | --- |
| [`galvin_marmorino`](../formal/Zykov/Question.lean) | The premise and conclusion use only standard graph notions. The output contains an induced subgraph isomorphic to the complement of the Turán graph. |
| [`graph_criteria`](../formal/Zykov/Question.lean) | The four conditions in the proof are necessary and sufficient in the nonempty-parts range. |
| [`question_6_3`](../formal/Zykov/Main.lean) | Selecting one representative per part proves the exact independence number in that range. |
| [`feasible_graph_iff`](../formal/Zykov/Graphs.lean) and [`Copy.isomorphism`](../formal/Zykov/Induced.lean) | The matrix model agrees with mathlib on degree, independence and the induced graph. |

The [generator](../results/induced-zykov/construct.py) computes a graph directly from the three parameters. The [checker](../results/induced-zykov/check.py) reads just a certificate. It checks every edge, degree, selected part and independence bound without using the generator or a flow routine. The formal theorem concerns existence. The executable is tested separately and can use a different realization.

To inspect a single graph or repeat the larger finite runs, use

```sh
python -B results/induced-zykov/check.py results/induced-zykov/examples/19-6-4.json
python -B results/induced-zykov/verify.py --through 64
python -B results/induced-zykov/cuts.py
```

The [check record](../results/induced-zykov/SOURCES.md#reproducible-checks) gives the exact ranges, counts and limits of those computations.

## LinkStones

Run `python -B verify.py --linkstones` to build the Lean proofs. Allow several minutes and a few GB of memory. No mathlib installation is needed.

| Declaration | What to inspect |
| --- | --- |
| [`Move` and `Wins`](../results/linkstones/lean/Common.lean) | Each new stone touches a stone placed on an earlier turn. The player to move wins exactly when some move leaves a losing board, so the full board loses. |
| [`OpeningGoal`](../results/linkstones/lean/OpeningGoal.lean) | The rule for all 64 squares and the count of 32. The player to move after the opening is the second player. |
| [`all_openings`](../results/linkstones/lean/All.lean) | The proof of that statement. |

The [Python check](../results/linkstones/verify.py) verifies the same tables separately and compares the reduction with direct play on 4,096 small positions. For a second kernel pass, run `python -B results/linkstones/replay.py --recheck`.

## Six-dimensional LinkStones

Use `python -B verify.py --cube-six`. The extra step needs Lean 4.33.1 with `leanchecker` and no mathlib. The [replay](../results/cube-six/replay.py) builds in a temporary directory, checks the pinned definitions and axiom reports, rechecks every module, then repeats the table proof with a deliberately missing reply and requires rejection.

The [rules](../results/cube-six/lean/Game.lean) test all placements against the occupied vertices from before the turn. The [geometric statement](../results/cube-six/lean/Choices.lean) identifies a ball around an arbitrary center and one additional vertex at distance two. [Classification.lean](../results/cube-six/lean/Classification.lean) proves the equivalence for every legal play through turn three. [Puzzle.lean](../results/cube-six/lean/Puzzle.lean) gives the exact list of 15 winning moves when zero and its six neighbors are occupied.

The [Python verifier](../results/cube-six/verify.py) checks the [first 14 masks](../results/cube-six/positions.txt) for the winner and [16 more](../results/cube-six/additional.txt) for the converse. It enumerates all possible third moves for each size of the second turn. The [tests](../results/cube-six/test_check.py) compare the bit operations with ordinary sets.

## Four-row LinkStones

Use `python -B verify.py --four-rows` for the [Lean replay](../results/four-rows/replay.py) with `leanchecker` from Lean 4.33.1. The script creates a fresh directory, checks the rules against their recorded digest, verifies all modules and axiom reports, rechecks the proof terms and tests rejection of an illegal reply and an incorrect automaton bit.

[Board.lean](../results/four-rows/lean/Board.lean) relates the [two-mask game](../results/four-rows/lean/Game.lean) to moves on previously occupied cells. [FourRows.lean](../results/four-rows/lean/FourRows.lean) and [Minimum.lean](../results/four-rows/lean/Minimum.lean) prove the winner and the optimal two-square rule. Read [the statements](../results/four-rows/lean/Audit.lean) with zero-based column first, then row. The [Python verifier](../results/four-rows/verify.py) checks a separate 108-pattern certificate. The [proof guide](../results/four-rows/PROOF.md) explains why both tables cover infinitely many boards.

The [column proof](../results/four-rows/SCAN.md) checks more than the two fixed squares. The same rules give [every opening](../results/four-rows/lean/OpeningMap.lean), the [exact count](../results/four-rows/lean/OpeningCount.lean) and the winner in [every position after an opening](../results/four-rows/lean/Scanner.lean). The [independent program](../results/four-rows/scan.py) uses a one-column delay to check the automaton for all widths. It compares the answers and minimum-size moves with direct play on 12,750 reachable positions. Run [discover.py](../results/four-rows/discover.py) to reproduce the table from finite games.

## Staircases

After [setting up mathlib](../formal/README.md), run `python -B verify.py --staircases`. It builds the general theorem and the two-shape proof.

| Declaration | What to inspect |
| --- | --- |
| [`AnyNumberOfDiagrams`](../results/staircases/Many.lean) | The general statement, given before its proof. The number of shapes is the parameter `gap`. |
| [`many_result`](../results/staircases/Many.lean) | The proof for every positive number of shapes. |
| [`Conjecture61`](../results/staircases/lean/Goal.lean) | The four claims of the original two-shape conjecture. |

The [result page](../results/staircases/README.md#how-the-formal-statement-corresponds-to-the-paper) explains how row lengths, scores and connections are encoded. The [Python check](../results/staircases/verify.py) builds small cases separately.

## Randić index bounds

After [setting up mathlib](../formal/README.md#randić-index-bounds), run `python -B verify.py --cazenave`. It builds the counterexamples to five archive entries and the four rows of Table 1, then audits their axioms.

| Declaration | What to inspect |
| --- | --- |
| [`index` and `rho`](../formal/Cazenave/Question.lean) | The Randić index sums over mathlib’s edge set, so each edge counts once. The eigenvalues are mathlib’s, in decreasing order with multiplicity. Index 0 is the largest. |
| [`BridgeQuestion.Goal`](../formal/Cazenave/BridgeQuestion.lean) | A graph on $`2k`$ vertices with radius 3 breaking the bound, for every $`k\ge29`$. |
| [`RankQuestion.Goal`](../formal/Cazenave/RankQuestion.lean) | Row 1 with the rank of the Laplacian and the equality cases. |
| [`TailQuestion.Goal`](../formal/Cazenave/TailQuestion.lean) | Row 10. The lower bound, graphs approaching it at every radius, and explicit failures at radius 3. |
| [`RadiusQuestion.Goal`](../formal/Cazenave/RadiusQuestion.lean) and [`DiameterQuestion.Goal`](../formal/Cazenave/Question.lean) | Rows 11 and 22. The first includes the bound with the maximum degree. For row 22 that is [`degree_answered`](../formal/Cazenave/DiameterDegree.lean). |

The [audit](../formal/CazenaveAudit.lean) checks that each final theorem proves the statement in its question file. The Python checks for [entry 806941](../results/bridge-radius/verify.py) and [the four rows](../results/cazenave-table/verify.py) do not use Lean.

## Randić index and rank

The [Python check](../results/randic-rank/verify.py) runs with `python -B verify.py`. It stores each large graph as classes of vertices with identical neighbors, computes the rank exactly and certifies each eigenvalue bound by a positive definite matrix of rational numbers. The checker also verifies both [graphs used in Lean](../results/randic-rank/HUBS.md).

With `--cazenave`, [the audit](../formal/CazenaveAudit.lean) checks [`RankBounds.answered`](../formal/Cazenave/RankBoundsAnswer.lean) against [`RankBounds.Goal`](../formal/Cazenave/RankBoundsQuestion.lean). This uses the adjacency rank, the largest adjacency and Laplacian eigenvalues, the unordered edge sum and the graph diameter. It checks the axioms of [the linear gap estimate](../formal/Cazenave/HubFirst.lean) too. The same audit checks [`RankBounds.corrected`](../formal/Cazenave/RankReplacement.lean) against the [four universal inequalities](../formal/Cazenave/RankCeilings.lean). They include rounding down half the rank before multiplying by the adjacency or Laplacian eigenvalue. The [optimality statements](../formal/Cazenave/RankOptimal.lean) are proved for the chain in [ChainGrowth](../formal/Cazenave/ChainGrowth.lean) and [ChainQuadratic](../formal/Cazenave/ChainQuadratic.lean). The audit includes the exact threshold for a bounded gap and an explicit linear bound on the deficit from the optimal quadratic coefficient. The [three equality statements](../formal/Cazenave/RankEquality.lean) describe the parts of a graph by open neighborhoods. The audit matches each one to a [proof of both implications](../formal/Cazenave/RankAttained.lean). The independent script tests all three predictions on all 771 connected labelled graphs with two to five vertices, using rational bounds with a tolerance of one millionth. The Lean statements are exact.

## A tree of rooms

Run `python -B verify.py --clique-tree`. The [replay](../results/clique-tree/replay.py) builds from source with Lean 4.33.1 and Std, audits the declarations and invokes `leanchecker` for every module. The [rules](../results/clique-tree/lean/TreeGame.lean) quantify over individual seats. [The strategy](../results/clique-tree/lean/Reply.lean) proves that every winning reply has the prescribed room counts and those counts are attainable. [The matching criterion](../results/clique-tree/lean/SimplePaths.lean) requires only one rooted description of the tree and quantifies over paths without repeated rooms. [The corridor formula](../results/clique-tree/lean/Starts.lean) covers all positive capacities. [The puzzle](../results/clique-tree/lean/Door.lean) numbers rooms A through H from zero.

The [independent move check](../results/clique-tree/verify.py) takes nonempty subsets of available seats directly from the adjacency relation and compares every winning turn with the rule. [The matching check](../results/clique-tree/check_pairs.py) enumerates simple paths and all matchings on every tree shape through eleven vertices, for capacities from one through one more than the tree size. The larger move check is `python -B results/clique-tree/verify.py --full`.

## Repeated columns

Run `python -B verify.py --columns` for all twelve shapes, including the five-site fan. For just the four boards in the puzzle, run `python -B results/columns/replay.py --group puzzle --recheck --negative`. The [replay](../results/columns/replay.py) builds from source, checks the printed axiom reports and runs `leanchecker`. A reversed outcome bit must cause the kernel to reject the affected proof.

[The formal test](../results/columns/lean/Invariant.lean) keeps track of all possible moves, including which old neighbors are needed in the next column. It checks every continuation from each stored state. [The period argument](../results/columns/lean/Period.lean) verifies the complete opening map and initial winner at every length given a repeated state and the short cases. [The puzzle proof](../results/columns/lean/Flips.lean) checks all four lists at width eight and the alternation criterion.

[The Python check](../results/columns/verify.py) delays each column until both adjacent columns are known. It verifies 47,796 states and 862,420 transitions. Run `python -B results/columns/verify.py --full` for an additional comparison with explicit minimax on boards through 16 sites, limited to eight columns. [The discovery script](../results/columns/discover.py) regenerates the tables independently of the formal verification.

## A ring of rooms

Run `python -B verify.py --rings` to build the general theorems, the seven-room puzzle and the least periods for one through ten seats. The [replay](../results/rings/replay.py) starts in a fresh directory with the [common game rules](../results/clique-tree/lean/TreeGame.lean), checks axiom reports, runs `leanchecker` and requires rejection of an altered answer. The [reverse step](../results/rings/lean/Reverse.lean) establishes pure periodicity without a search bound. [The final three games](../results/rings/lean/Return.lean) and the [capacity bound](../results/rings/lean/Bound.lean) apply even to periods that were only assumed to work eventually.

The [Python tests](../results/rings/verify.py) compare labeled pairs, color counts and direct minimax. The larger run is `python -B results/rings/verify.py --full --through 20`. The [C++ programs](../results/rings/README.md#play-and-verify) handle the largest cases up to 24 seats. One finds the period, the other checks the full return, win count and a different winner for each necessary shift. The period table beyond ten seats rests on these computations.

## Three circular rows

Run `python -B verify.py --circular` to check the [three-row cylinder](../results/circular/). The [replay](../results/circular/replay.py) builds the rules and checks all nine ways the first and last columns can meet, then audits [the combined statements](../results/circular/lean/Audit.lean) and requires rejection of a reversed terminal answer. The full run can take hours. For a shorter check of the general reasoning with the table's correctness as a hypothesis, run `python -B results/circular/replay.py --logic --recheck --negative`.

[The independent Python traversal](../results/circular/verify.py) keeps the unresolved first-column requirements in each possible move. It checks 60,091 states and 245,023 transitions for all widths. Run `python -B results/circular/verify.py --full` for direct minimax on 83,340 positions through six columns. [The discovery program](../results/circular/discover.cpp) reproduces the table by a finite search. The [proof](../results/circular/PROOF.md) does not assume its guesses are valid.

## Star Kayles

Run `python -B verify.py --star-kayles` for the [Lean proof](../results/star-kayles/lean/Audit.lean). The [replay script](../results/star-kayles/replay.py) checks the eight packed rows, rejects a false value for a path of one edge and audits the combined results. Add `--logic` to the local replay command for a shorter run with the table checks left as hypotheses.

[The Python verifier](../results/star-kayles/verify.py) reconstructs the game on labeled graphs and independently checks the recurrence through the first period change at 76 spokes. Run `python -B results/star-kayles/verify.py --full` for 91 labeled boards through 12 edges. The [two C++ programs](../results/star-kayles/README.md#play-and-check) certify and cross-check all 4,097 rows separately. The Python verifier checks the larger table's format and reported extrema.

## Blue Pins

Run `python -B verify.py --blue-pins` for [both games](../results/blue-pins/). The [replay](../results/blue-pins/replay.py) checks ordinary Kayles first, then ten prefix offsets, every cut at every length, and the combined board theorem. It audits [23 statements](../results/blue-pins/lean/Audit.lean) and requires rejection of an altered two-pin value.

The [Python tests](../results/blue-pins/verify.py) check the table entries, all 10,000 legal openings, three recurrences and labeled pins with literal recoloring. Run `python -B results/blue-pins/verify.py --full` for all lengths through 2,400 and direct play through 17 pins.

## Two stars and five extra edges

Run `python -B verify.py --spokes` to build and replay the [extra-leaf theorem](../results/spokes/lean/Audit.lean) and all the winning moves of the two-star puzzle. The [script](../results/spokes/replay.py) imports the ordinary path proof from Star Kayles, checks 38 axiom reports and requires rejection of a false entry at eight spokes and 34 tail edges.

Run `python -B results/spokes/verify.py --full` for the [direct checks](../results/spokes/verify.py) including 131,072 subgraphs of the puzzle's larger component. [Separate instructions](../results/spokes/README.md#rebuild-the-large-table) reproduce all 2,049 rows by two independent C++ calculations. The default verifier compares the first eleven rows with the arbitrary-graph solver.

## Move one leaf

Run `python -B verify.py --tree-values` to build and replay [the proofs](../results/tree-values/lean/Audit.lean), check 50 axiom reports and require rejection of an altered opening count. The build uses Lean 4.33.1 with Std.

Run `python -B results/tree-values/verify.py --full` for [two computations](../results/tree-values/README.md#reproduce) of all opening scores on 35,471 centered trees, plus literal play on the puzzle pair and all connected graphs through seven vertices. The default run checks through 23 vertices for trees and six vertices for general graphs.

## Draw one line

Run `python -B verify.py --linear-values` to replay [the proofs](../results/linear-values/lean/Audit.lean), check 90 axiom reports and require rejection of a corrupted multiplication table. The script uses the game definitions from the adjacent tree-values directory.

Run `python -B results/linear-values/verify.py --full` to check every line, all 27,476 connected labeled graphs through six vertices, every connected shape through seven and the [implicit graph builder](../results/linear-values/build.py). The [hand calculation](../results/linear-values/PROOF.md) explains the winning line.

## Seven moves, seven answers

Run `python -B verify.py --thin-trees` to rebuild and replay [the degree and arm proofs](../results/thin-trees/lean/Audit.lean), check 53 axiom reports and require rejection of a false five-coin reply. The replay uses three modules from the tree-values result.

Run `python -B results/thin-trees/verify.py --full` to verify all ten finite tables, the first six doubling menus, 33,867 small game graphs and the complete [tree counts](../results/thin-trees/census.txt). The [C++ instructions](../results/thin-trees/README.md#verify-the-census) give a second census by literal play.

## One letter changes the winner

Run `python -B verify.py --hidden-values` for the [card proof](../results/hidden-values/lean/Audit.lean), 125 axiom reports, clean replay and rejection of a wrong count of edits. Five modules come from the tree-values result.

Run `python -B results/hidden-values/verify.py --full` to check all edits through nine labeled cards and all 70,144 small incidence matrices. The [C++ instructions](../results/hidden-values/README.md#reproduce-the-counts) replay 5,419,345,681 card transitions separately.

## A million coins

Run `python -B verify.py --wide-trees` for the [protected opening proofs](../results/wide-trees/lean/Audit.lean). The [replay](../results/wide-trees/replay.py) imports Counting, Game and Arena from the two earlier tree results, rebuilds the forest theory, checks axioms and requires rejection of a swapped branch selector. The [written proof](../results/wide-trees/PROOF.md) supplies the graph interpretation, connecting path and final multiplicity argument. For the 1,024 small ordered option graphs run `python -B results/wide-trees/verify.py --full`.

## One more counter

Run `python -B verify.py --three-piles` for the [Lean replay](../results/three-piles/replay.py) of all three-pile values. It checks the 3,654 base cases, the five reductions, the labeled game and the bank strategy, then rejects a wrong reply. Run `python -B results/three-piles/verify.py --full` for independent tables and `node results/three-piles/check-play.cjs` for the offline game.

## One coin, nine ways

Run `python -B verify.py --pile-codes` for the [Lean replay](../results/pile-codes/replay.py) of the counting theorem, the one-short lemma and both puzzle answers. The 16,800-cell certificate takes several minutes. Use `python -B results/pile-codes/verify.py --full` for the direct recurrence or `node results/pile-codes/check-play.cjs` for the offline game.

## It worked until 173

Run `python -B verify.py --four-pile-exception` to check the [two counterexamples](../results/four-pile-exception/lean/Witness.lean) and both infinite families. Keep the earlier `pile-codes` folder. Run `python -B results/four-pile-exception/verify.py --full` and the separate C++20 [forward enumeration](../results/four-pile-exception/forward.cpp) for minimality.

## One pile tests the whole range

[Game.lean](../results/auxiliary-nim/lean/Game.lean) defines legal moves, constructs the mex function and proves the Nim base case and bounds. In [Window.lean](../results/auxiliary-nim/lean/Window.lean), `conjecture3` proves the boundary result. `sharp` gives the least auxiliary size and `one_test` the single witness for an entire range. Run `python -B verify.py --auxiliary-nim` to include a clean Lean build, kernel replay, axiom audit and a false-threshold control. The [direct verifier](../results/auxiliary-nim/verify.py) enumerates legal moves at 52,224 positions.

## Why the third stone matters

[Board.lean](../results/setnim-covers/lean/Board.lean) defines a move by its support. [Covers.lean](../results/setnim-covers/lean/Covers.lean) proves `bounded_moves`, `bounded_play` and `all_invariants`. [Sharp.lean](../results/setnim-covers/lean/Sharp.lean) proves the lower bound for arbitrary r ≥ 3. Run `python -B verify.py --setnim-covers` for the full replay. [Independent tests](../results/setnim-covers/verify.py) include direct play through four piles and certificate checks through five piles.

## When is adding one everywhere unique?

[Layers.lean](../results/setnim-boundary/lean/Layers.lean) proves `all_ones` and `uniqueness`, using the game definitions of entry 26. [Deletions.lean](../results/setnim-boundary/lean/Deletions.lean) proves `additive_lift` and `additive_deletions`. Use `python -B verify.py --setnim-boundary` for a clean build, replay and negative control. The [finite comparison](../results/setnim-boundary/verify.py) tests 126 games and a five-cycle.

## Take one from three

Run `python -B verify.py --six-piles` to replay the [six-pile proof](../results/six-piles/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks the statement fingerprints, rebuilds in a temporary directory, runs the kernel checker, audits axioms and tests an incorrect opening. The [independent verifier](../results/six-piles/verify.py) rebuilds the lookup from legal moves, checks all 35,949 local identities and verifies the smallest exception. Run `node results/six-piles/check-play.cjs` for the offline game.

## The two ways to take seven

[Four.lean](../results/nim-transfer/lean/Four.lean) proves `criterion` and `wins_iff`. [Blocks.lean](../results/nim-transfer/lean/Blocks.lean) checks the state product bound, transfer, common additive period and ray formula. Run `python -B verify.py --nim-transfer` for kernel replay and a negative control. The [independent verifier](../results/nim-transfer/verify.py) also compares all replies with literal minimax and checks the period certificate.

## A clock for any number of Nim heaps

[Tails.lean](../results/many-heaps/lean/Tails.lean) proves the uniform law for any finite-depth fixed component. [Heaps.lean](../results/many-heaps/lean/Heaps.lean) instantiates it on arbitrary lists. Run `python -B verify.py --many-heaps` for kernel replay and a negative control. [The direct checker](../results/many-heaps/verify.py) certifies the five-heap example by comparing the marks at two aligned boundaries.

## One stone turns zero into n + 3

[Kernels.lean](../results/one-stone/lean/Kernels.lean) checks the two conditions in the periodicity criterion. [Binary.lean](../results/one-stone/lean/Binary.lean), [Sparse.lean](../results/one-stone/lean/Sparse.lean) and [Three.lean](../results/one-stone/lean/Three.lean) prove the threshold results and counterexamples. Run `python -B verify.py --one-stone` for a second kernel replay and a negative control. The program reduction has a written proof.

## Same total, different winner

Run `python -B verify.py --seven-piles` to replay the [seven-pile proof](../results/seven-piles/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks the goal file digest, rebuilds in a temporary directory, runs the kernel checker, audits axioms and tests an incorrect opening. The [independent verifier](../results/seven-piles/verify.py) checks the 1,024 local identities and all 42 labeled opening choices across both positions.

## How long can you hold out?

Run `python -B verify.py --shortest-play` to replay the [game length proof](../results/shortest-play/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks the goal file digest, rebuilds in a temporary directory, runs the kernel checker, audits axioms and tests an incorrect game length. The [independent verifier](../results/shortest-play/verify.py) checks 38,760 six-pile boards, 31,824 seven-pile boards and 4,945 replies in the strategy.

## The seven-cycle is the only exception

The [full Lean module](../results/girth-seven/lean/SevenCycle.lean) imports Quintero’s theorem from a [pinned project](https://github.com/king-tero/well-ve-covered-girth/tree/bd2afbfd9ce209f56c636f6b78f1b0f335772d41) using Lean and mathlib 4.34.1. Follow [the setup instructions](../results/girth-seven/README.md#reproduce) and set `WELL_VE_PROJECT` to that checkout. Run `python -B verify.py --girth-seven` to audit the nine declarations, replay the module and reject an altered size on the seven-cycle. The [Python checks](../results/girth-seven/verify.py) enumerate unicyclic graphs and count the minimal sets of the McGee and Coxeter graphs.

## Longest generalized Zeckendorf games

[Strategy.lean](../results/zeckendorf/lean/Strategy.lean) proves optimality, uniqueness and factorization. Use `python -B verify.py --zeckendorf` to run the second kernel replay and negative control. The direct counting formulas have a [written proof](../results/zeckendorf/PROOF.md) and independent Python checks.

## Every turn between the extremes

[Greedy.lean](../results/tribonacci/lean/Greedy.lean) and [Interval.lean](../results/tribonacci/lean/Interval.lean) prove Conjecture 3.5 and the interval theorem. Use `python -B verify.py --tribonacci` for the full replay and a test of the corrected third denomination.

## Five ones and a mountain

Run `python -B verify.py --pass-length` to replay the [period proof](../results/pass-length/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks the goal file digest, rebuilds in a temporary directory, runs the kernel checker, audits axioms and tests an incorrect game length. The [independent verifier](../results/pass-length/verify.py) checks the entire 1,428-entry table, all 7,839 eligible partitions through 31 counters, and the game graph examples through height 80.

## One coin can escape the main branch

[BranchCounts.lean](../results/branches/lean/BranchCounts.lean) proves the exact four-digit criterion and the seven-coin witness. [BranchGame.lean](../results/branches/lean/BranchGame.lean) proves label-preserving factorization. Run `python -B verify.py --branches` for the axiom audit, second replay and false-digit control.

## Either player can prevent all splits

[Force.lean](../results/no-split/lean/Force.lean) verifies the published priority rule from either seat. [ExactLength.lean](../results/no-split/lean/ExactLength.lean) checks the length and the period-eight outcome. Run `python -B verify.py --no-split` for the second replay and false-length control.

## The constant behind 0.6601

[Enclosure.lean](../results/combine-constant/lean/Enclosure.lean) proves an integer interval containing every later ratio. [Extremes.lean](../results/combine-constant/lean/Extremes.lean) checks the unique maximizing digits for these ratios. [Balance.lean](../results/combine-constant/lean/Balance.lean) checks the finite adjoint identity and six decimal places. Run `python -B verify.py --combine-constant` for the recheck and negative control. The real analysis is in the written proof.

## Every possible length of the nonconstant game

[Policy.lean](../results/variable-game/lean/Policy.lean) and [Interval.lean](../results/variable-game/lean/Interval.lean) prove the longest-play and interval theorems. [Linear.lean](../results/variable-game/lean/Linear.lean) checks the exact coin accounting in the original game. Run `python -B verify.py --variable-game` for the second replay and the false-weight control. The linear scan, sharp deficit and bound on missing lengths for arbitrary starts are written proofs.

## Gaussian summand counts and a one-third gap law

[Matching.lean](../results/digit-laws/lean/Matching.lean) proves the joint generating recurrence. [Gaps.lean](../results/digit-laws/lean/Gaps.lean) and [Third.lean](../results/digit-laws/lean/Third.lean) verify the finite gap identities and convergence bound. Run `python -B verify.py --digit-laws` for the recheck and false-count control. The local limit theorem and distributional analysis are written proofs.

## One more pile

Run `python -B verify.py --more-piles` to replay the [game-length proofs](../results/more-piles/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks the goal file digests, rebuilds in a temporary directory, runs the kernel checker, audits axioms and tests an incorrect game length. The [independent verifier](../results/more-piles/verify.py) recomputes 3,564 certificate entries and checks 34,746 formula evaluations, 33,193 winners, 31,479 largest-pile shifts, 66,623 further shifts and 280 opening types.

## The winner for every nonconstant game from units

[Solution.lean](../results/all-starts/lean/Solution.lean) constructs the forced-length strategy for all starts. [Outcome.lean](../results/all-starts/lean/Outcome.lean) proves the winner equivalence and checks the exceptional 74-unit start. Run `python -B verify.py --all-starts` to replay the proof and reject the altered length.

## Sharp winner thresholds for uniform Zeckendorf games

[Sharp.lean](../results/winner-thresholds/lean/Sharp.lean) proves the classification and least threshold for every pair of parameters. Run `python -B verify.py --winner-thresholds` to replay it with the shared uniform move rules and a negative control.

## The last false start

Run `python -B verify.py --diagonal-period` to replay the [proofs of periodicity and exact starting indices](../results/diagonal-period/lean/Audit.lean) with Lean 4.33.1 and Std. This checks source digests, rebuilds in a temporary directory, runs leanchecker, audits axioms and tests a false earlier cutoff. The [independent verifier](../results/diagonal-period/verify.py) checks 1,016,073 positions in 29 rulesets, 12,673 lines and 50,808 candidate periods. It also checks the two outcomes used in [the prior-work comparison](../results/diagonal-period/RELATED.md) directly from the three moves.

## Sharp multiplayer Zeckendorf cutoffs

[Result.lean](../results/multiplayer/lean/Result.lean) checks all forcing seats and the least cutoff for $p\ge c+2$. Run `python -B verify.py --multiplayer` for the proof, kernel replay and negative control.

## A team wins at the printed cutoff

[Examples.lean](../results/team-bound/lean/Examples.lean) and [Choices.lean](../results/team-bound/lean/Choices.lean) refute the printed team threshold for forced play and for a game with decisions. Run `python -B verify.py --team-bound` for both examples and the unbounded family.

## The 2,027-counter game

Run `python -B verify.py --nested-colors` to replay the [proofs for nested limits](../results/nested-colors/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks statement digests, rebuilds, runs leanchecker, audits axioms and tests an incorrect duration. The [independent verifier](../results/nested-colors/verify.py) checks 15,315 boards in 56 systems, 1,050 certificate entries and 3,080 larger three-color boards with an independent pile.

## A corrected team bound

[Corrected.lean](../results/team-repair/lean/Corrected.lean) verifies a replacement for the printed team bound. Run `python -B verify.py --team-repair` to replay the proof, coupling argument and growth calculation.

## How much gold?

Run `python -B verify.py --gold-pile` to replay the [Sprague-Grundy proofs](../results/gold-pile/lean/GoldAudit.lean) with Lean 4.33.1 and Std. The replay checks source digests, rebuilds, runs leanchecker, audits axioms and tests a false losing count. The [independent verifier](../results/gold-pile/verify.py) checks 101,695 values, 657,020 winning moves and 64,736 combined positions.

## Two allies against everyone else

[Majority.lean](../results/two-allies/lean/Majority.lean) proves the infinite tail. [verify.py](../results/two-allies/verify.py) and [rotations.py](../results/two-allies/rotations.py) check the finite ranges by two representations. Run `python -B verify.py --two-allies` for the Lean proof and `python -B results/two-allies/rotations.py` for the independent game check.

## The 121-board trap

Run `python -B verify.py --height-test` to replay the [finite test proofs](../results/height-test/lean/HeightAudit.lean) with Lean 4.33.1 and Std. This checks file digests, rebuilds, runs leanchecker, audits axioms and checks rejection of a swapped board. The [independent verifier](../results/height-test/verify.py) checks 6,144 proposed tests and 39 sharp examples.

## Cross out 80 moves

Run `python -B verify.py --all-piles` to replay the [minimum-list proofs](../results/all-piles/lean/AllAudit.lean) with Lean 4.33.1 and Std. This checks source digests, rebuilds, runs leanchecker, audits axioms and rejects a deliberately broken cap. The [Python check](../results/all-piles/verify.py) compares 46,871 boards, 604 smaller words and all 45 solutions to the puzzle.

## Four-row Chomp

Run `python -B verify.py --chomp` for the [extension theorems](../results/chomp/lean/Audit.lean) with Lean 4.33.1 and Std. The replay checks source hashes, rebuilds every module, runs leanchecker, audits the axioms and requires rejection of a false inequality. The default [Python check](../results/chomp/verify.py) compares every board through width 18 against direct play and checks an exact period by two implementations. Run `python -B results/chomp/verify.py --catalogue` to reproduce the total through width 500 and compare 301 width summaries with the [published reference](../results/chomp/STATUS.md#computational-comparison).

## Three-row Chomp growth

Use `python -B verify.py --chomp-growth` after running `lake exe cache get` in [formal](../formal/). The [replay](../results/chomp-growth/replay.py) uses Lean and mathlib 4.33.1. It checks file digests, rebuilds all 18 proof modules in isolation, audits the [axioms](../results/chomp-growth/lean/Audit.lean), replays the declarations with leanchecker and rejects the use of the 1.621 proof at 1.622. The default [finite check](../results/chomp-growth/verify.py) compares all 39,710 boards through width 60, builds the sequences through 1,000 and checks the weighted estimates with exact fractions. The [proof](../results/chomp-growth/PROOF.md) explains how the finite inequalities imply lower density bounds.

## Eleven losing shapes

Run `python -B verify.py --eleven` with Lean 4.33.1 and Std. The [replay](../results/eleven/replay.py) rebuilds nine modules, checks the [axioms](../results/eleven/lean/Audit.lean), runs leanchecker and rejects a stronger bound that fails at 37. Lean verifies every entry of the finite certificate in the kernel. The [Python check](../results/eleven/verify.py) independently rebuilds the table and offsets and compares every board through width 100 with direct play.

## Chomp with hidden rows

Run `python -B verify.py --hidden-rows` after `lake exe cache get` in [formal](../formal/). The [replay](../results/hidden-rows/replay.py) checks 22 modules using Lean and mathlib 4.33.1, verifies the [axiom reports](../results/hidden-rows/lean/Audit.lean), replays declarations and rejects a modification that would fail already at index zero. The [Python check](../results/hidden-rows/verify.py) compares direct play through width 64, tests all 501,501 table entries through index 1,000 and reconstructs the counting argument on 2,011 windows.

## Eight cards, 480 turns

Run `python -B verify.py --eight` after `lake exe cache get` in [formal](../formal/). The [proof map](../results/eight/LEAN.md) covers the printed inequalities, the general upper bound and attainment. The [replay](../results/eight/replay.py) checks 22 modules with Lean and mathlib 4.33.1, replays declarations and rejects substituting 42 for 60. The [finite tests](../results/eight/verify.py) include 9,600 direct terms and 276 constructions.

## Three-row Chomp periods

Run `python -B verify.py --chomp-periods` with the same mathlib cache. The [replay](../results/chomp-periods/replay.py) checks 24 modules, including nine from the growth argument, two from the hidden-row bounds and six from the eight-card result. It audits the [axioms](../results/chomp-periods/lean/Audit.lean) and rejects changes to both the exponent and the deletion index. The [finite check](../results/chomp-periods/verify.py) compares 20,824 boards with direct play, checks two joint state returns, computes the new and previous bounds and tests the [deletion rule](../results/chomp-periods/STARTS.md) on all 75,466 pairs of starts through width 940. The [optional ordering experiment](../results/chomp-periods/experiment/) is independent of the proof.

## Two chains

Run `python -B verify.py --two-chains` with Lean and mathlib 4.33.1. Include `Mathlib.Computability.Halting` in the compiled cache. The [replay](../results/two-chains/replay.py) rebuilds ten modules, runs leanchecker, checks [49 declarations](../results/two-chains/lean/Audit.lean) for extra axioms and requires Lean to reject moving a start from eight to seven. The [finite test](../results/two-chains/verify.py) builds nine orders from their edges and plays 19,044 distinct boards counted separately by order. The [positive result for formulas](../results/two-chains/FORMULAS.md) is a written proof.

## Five players, three against two

Run `python -B verify.py --five-players` with Lean 4.33.1 and Std. [Final.lean](../results/five-players/lean/Final.lean) proves the exact least cutoffs of 11, 28 and 62, the three lower-bound witnesses, and the Fibonacci impossibility for seats 3 and 5. The [replay](../results/five-players/replay.py) generates the 30 seating proofs, checks their axioms, replays them with leanchecker and rejects a changed transition. The SAT solver used in discovery is unnecessary.

The [default computation](../results/five-players/verify.py) checks 183,757 board and turn combinations and 1,584 certificate rows. Run `python -B results/five-players/independent.py` for [a second calculation](../results/five-players/independent.py) that uses relative seats, works from the larger team’s point of view, and checks the unbounded cases without the learned clauses.
