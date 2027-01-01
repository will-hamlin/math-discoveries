# Catalogue

[Home](README.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

## Graph theory

### 1. [The most reliable edge can leave a smaller vertex cut](results/vertex-reliability/)

[Proof](results/vertex-reliability/PROOF.md) · [Illustrated note](results/vertex-reliability/note.pdf) · [Lean](lean/Discoveries/Seven.lean) · [Python](results/vertex-reliability/verify.py) · [Source](results/vertex-reliability/SOURCES.md)

**Counterexample to a published implication.** Every vertex survives independently with probability ½. A single edge added to a connected graph with minimum degree two can attain maximum reliability among all graphs on seven vertices with eleven edges while another addition achieves higher vertex connectivity.

**✅ Lean verified.** `Seven.counterexample` proves this assertion, `Seven.only_connectivity_increase` checks uniqueness of the connectivity improvement, and `Seven.two_profiles` bounds every survivor count for every eligible graph by one of two explicit rows.

**Further results.** The written proofs establish [minimality](results/vertex-reliability/MINIMALITY.md), the [exact probability where the optimal design changes](results/vertex-reliability/PROOF.md#an-exact-switch), and [the choices of two spectral heuristics](results/vertex-reliability/SPECTRAL.md).

### 2. [Galvin and Marmorino’s induced-subgraph question](results/induced-zykov/)

[Proof](results/induced-zykov/PROOF.md) · [Illustrated note](results/induced-zykov/note.pdf) · [Lean](formal/Zykov/Question.lean) · [Flow lemma](results/induced-zykov/FLOW.md) · [Dense case](results/induced-zykov/DENSE.md) · [Generator](results/induced-zykov/construct.py) · [Source](results/induced-zykov/SOURCES.md)

**Affirmative answer to Question 6.3.** If a $`d`$-regular graph on $`n>0`$ vertices with independence number at most $`a`$ exists, one can choose such a graph to contain an induced balanced union of $`a`$ cliques on $`\min(\lfloor n/2\rfloor,n-d)`$ vertices. The proof also characterizes feasible triples.

**✅ Lean verified.** [`Zykov.galvin_marmorino`](formal/Zykov/Question.lean) states the full implication using mathlib graph definitions. The induced graph is isomorphic to the complement of a Turán graph. `Zykov.graph_criteria` proves the feasibility test in the normalized range. The [proof guide](formal/) maps the two results to the written argument.

**Independent computation.** A separate checker has validated 20,427 generated graphs through order 64. [Sources and scope](results/induced-zykov/SOURCES.md) distinguish the question from related counting problems and prior constructions.

### 5. [A second eigenvalue above the Randić index minus log radius](results/bridge-radius/)

[Proof](results/bridge-radius/PROOF.md) · [Lean](formal/Cazenave/BridgeAnswer.lean) · [Python](results/bridge-radius/verify.py) · [Source and prior work](results/bridge-radius/SOURCES.md)

**Counterexample to an archive entry.** Entry 806941 of the Duhamel–Cazenave archive proposes $`\lambda_2\le R-\log r`$. Two copies of $`K_k`$, each missing one edge $`ab`$ and joined at the vertices $`a`$, have radius 3 and break the bound for every $`k\ge29`$.

**✅ Lean verified.** [`BridgeRadius.answered`](formal/Cazenave/BridgeAnswer.lean) proves connectedness, radius 3, diameter 5 and the failure of the bound for every $`k\ge29`$.

**Close precedents.** The source paper already uses two cliques joined by an edge for a related bound. The new step is raising the radius to 3.

### 6. [Four Randić index bounds in Lean](results/cazenave-table/)

[Row 1](results/cazenave-table/ROW-1.md) · [Row 10](results/cazenave-table/ROW-10.md) · [Row 11](results/cazenave-table/ROW-11.md) · [Row 22](results/cazenave-table/ROW-22.md) · [Lean](formal/Cazenave.lean) · [Python](results/cazenave-table/verify.py) · [Prior work](results/cazenave-table/README.md#prior-work)

**Formal proofs of known answers.** Wangchaohong Ke settled these four rows of Cazenave’s Table 1 first. Rows 1, 11 and 22 hold. Row 10 fails.

**✅ Lean verified.** The proofs cover the whole statements, the equality cases of row 1, and the infimum of $`2R-\rho`$ at every radius for row 10.

### 7. [Four bounds on the Randić index by adjacency rank](results/randic-rank/)

[Proof](results/randic-rank/PROOF.md) · [Python](results/randic-rank/verify.py) · [Source and prior work](results/randic-rank/SOURCES.md)

**Counterexamples to four archive entries.** Entries 481680, 477903, 501180 and 2322190 of the Duhamel–Cazenave archive bound the Randić index using the adjacency rank and a largest eigenvalue. Chains of complete bipartite graphs, and one vertex joined to eight of them, break all four.

**Corrected bounds.** The written proof shows $`R\le\lfloor q/2\rfloor\mu/2`$ and $`R\le\lfloor q/2\rfloor\rho\le(q+\rho)^2/8`$.

**✅ Lean verified for all four refutations, the corrected inequalities, sharpness and equality.** [Two graphs](results/randic-rank/HUBS.md) suffice in [Lean](formal/Cazenave/RankBoundsAnswer.lean). The [Python checker](results/randic-rank/verify.py) also verifies the original smaller witnesses. Lean [proves the corrected bounds](formal/Cazenave/RankReplacement.lean). It also proves the [optimality statements](formal/Cazenave/RankOptimal.lean) and the rank-six threshold. The [equality proof](formal/Cazenave/RankAttained.lean) classifies all three cases.

### 34. [The seven-cycle is the only exception](results/girth-seven/)

[Proof](results/girth-seven/PROOF.md) · [Lean](results/girth-seven/lean/SevenCycle.lean) · [Source and scope](results/girth-seven/STATUS.md)

At girth at least seven, a connected well-ve-covered graph on at least two vertices admits an efficient dominating set exactly when it is not the seven-cycle. [Earlier work covers this characterization and Conjecture 5.6](results/girth-seven/STATUS.md). This formalization uses [Quintero’s earlier exclusion](https://doi.org/10.5281/zenodo.25372806) at minimum degree three.

## Combinatorial games

### 3. [Exactly half the openings win at 8 × 8 LinkStones](results/linkstones/)

[Explanation](results/linkstones/README.md) · [Illustrated note](results/linkstones/note.pdf) · [Lean](results/linkstones/lean/All.lean) · [Python](results/linkstones/verify.py) · [Source and literature check](results/linkstones/STATUS.md)

**Answer to an open question.** Oginuma and Shinoda ask who wins LinkStones on an ordinary 8 × 8 board. The first player can force a win from exactly 32 of the 64 squares. All four corners win, every other edge square loses, and all but eight interior squares win.

**✅ Lean verified.** `LinkStones.all_openings` classifies every opening and proves the count. `LinkStones.corner` proves the corner opening from a separate table, and `LinkStones.only_c3` solves a four-square endgame.

**Computer-assisted.** Search programs found the reply tables. Lean and a separate Python checker verify them without relying on the search.

### 8. [The winning shape in six-dimensional LinkStones](results/cube-six/)

[Proof](results/cube-six/PROOF.md) · [Illustrated note](results/cube-six/note.pdf) · [Puzzle](results/cube-six/puzzle.png) · [Lean](results/cube-six/lean/Classification.lean) · [Python](results/cube-six/verify.py) · [Source and literature check](results/cube-six/STATUS.md)

**Answer to a higher-dimensional case.** Oginuma and Shinoda solve dimensions one through five. On the six-dimensional cube every opening wins. A third move wins exactly when it leaves a center, all six neighbors and one vertex two steps away.

**✅ Lean verified.** `CubeSix.first_player` proves the winner. `CubeSix.all_third_moves` classifies every legal third move. `CubeSix.exactly_fifteen` proves that only the 15 single choices win when the opponent took all six neighbors.

### 9. [Every winning opening in four-row LinkStones](results/four-rows/)

[All openings](results/four-rows/openings.png) · [Eightfold jump](results/four-rows/eightfold.png) · [Illustrated proof](results/four-rows/openings.pdf) · [Automaton](results/four-rows/SCAN.md) · [Find a move](results/four-rows/scan.py)

[Proof](results/four-rows/PROOF.md) · [Illustrated note](results/four-rows/note.pdf) · [Puzzle](results/four-rows/puzzle.png) · [Lean](results/four-rows/lean/Audit.lean) · [Python](results/four-rows/verify.py) · [Prior work](results/four-rows/STATUS.md)

**A case of Oginuma and Shinoda’s rectangular problem.** On a four-row grid with at least three columns, choose between row 1, column 2 and row 2, column 4. Starting at width three, the winning choices among these two repeat every five columns. With one or two columns the second player wins.

**✅ Lean verified.** [The audit](results/four-rows/lean/Audit.lean) covers the rules on occupied squares, the winner for every positive width, the impossibility of one fixed choice and the classification of every opening. The [103-state machine](results/four-rows/lean/machine.txt) also settles every position reached during play. Adding a column to a board of width $5k+3$ [multiplies the number of winning starts by eight](results/four-rows/lean/OpeningCount.lean).

### 10. [Move one door](results/clique-tree/)

[Puzzle](results/clique-tree/door.png) · [Solution](results/clique-tree/answer.png) · [Illustrated note](results/clique-tree/note.pdf) · [Proof](results/clique-tree/PROOF.md) · [Lean](results/clique-tree/lean/Audit.lean) · [Strategy](results/clique-tree/rooms.py) · [Prior work](results/clique-tree/STATUS.md)

**Extension of the tree theorem.** On $T\square K_m$, pair adjacent rooms without reuse. Every path of $m$ rooms must meet a paired room, and every paired room must start such a path with all other rooms unpaired. The second player wins exactly when this can be done. With one seat per room this recovers Oginuma and Shinoda’s perfect matching theorem.

**✅ Lean verified.** [The matching is unique](results/clique-tree/lean/SimplePaths.lean) whenever it exists. The proof gives [every winning opening on a corridor](results/clique-tree/lean/Starts.lean), the [solution to both floor plans](results/clique-tree/lean/Door.lean) and [all winning moves on the entire family](results/clique-tree/lean/TreeSolution.lean).

### 11. [Three changes. Three flips.](results/columns/)

[Puzzle](results/columns/puzzle.png) · [Answer](results/columns/answer.png) · [Illustrated note](results/columns/note.pdf) · [Proof](results/columns/PROOF.md) · [Lean](results/columns/lean/Flips.lean) · [Solver](results/columns/columns.py) · [Prior work](results/columns/STATUS.md)

**Which connections help the first player?** Start with a four-row board. In every column add the edge 1–4, then 1–3, then 2–4. The winner changes at every step exactly when the width is 8, 13, 18, 23, 28 or 33 modulo 35. At width 8 the winning openings number 4, 0, 12 and 0.

**✅ Lean verified.** [The proof](results/columns/lean/Audit.lean) covers all positions after a legal start for each of twelve column shapes at every width. A [five-cycle and a two-site column](results/columns/lean/SameStarts.lean) have exactly the same winning columns. The five-site [fan](results/columns/lean/FanRule.lean) has a 17-column pattern. The census of the ten connected shapes on at most four sites is checked separately in Python.

### 12. [A game with a billion-step period](results/rings/)

[Proof](results/rings/PROOF.md) · [Illustrated note](results/rings/note.pdf) · [Puzzle](results/rings/puzzle.png) · [Solver](results/rings/rings.py) · [Source and scope](results/rings/STATUS.md)

**An extension of the cyclic LinkStones results.** Around a ring, give each room the same number $m$ of seats. All seats in a room are adjacent. Through a door, only matching colors are adjacent. As the number of rooms grows, the winner repeats starting at length one.

**✅ Lean verified.** The [solution](results/rings/lean/Audit.lean) covers every position after a legal opening, at every capacity. [Any positive eventual period](results/rings/lean/Return.lean) has length at least $m+2$ and ends with a first-player win and two second-player wins when read from length one. Lean also verifies the [seven-room puzzle](results/rings/lean/Replies.lean) and the [shortest periods](results/rings/README.md#what-is-proved-where) through ten seats.

**Separate computation.** [Two C++ methods](results/rings/PROOF.md#large-periods) agree through 24 seats. At 23 seats the shortest period is 1,048,019,148 with 94,497,950 winning lengths for Player 1. This number lies outside the Lean checks.

### 13. [Three circular rows](results/circular/)

[Proof](results/circular/PROOF.md) · [Illustrated note](results/circular/note.pdf) · [Puzzle](results/circular/puzzle.png) · [Solver](results/circular/cylinder.py) · [Prior work](results/columns/STATUS.md#cylinders-and-tori)

**An extension of the circular LinkStones results.** With nine columns every opening wins. With ten all lose. With eleven every opening wins again. From 20 onward only the remainder modulo three matters. A multiple of three favors the second player. For remainder one, open on either edge row. For remainder two, choose the middle.

**✅ Lean verified.** [The proof](results/circular/lean/Audit.lean) covers every position after a legal opening and gives the exact onset and least period. The [winning reply](results/circular/replies.png) stabilizes at 25 columns. After an edge opening the only winning move at 24 takes both horizontal neighbors. At 27 it takes all three neighbors.

### 14. [The missing 58](results/star-kayles/)

[Proof](results/star-kayles/PROOF.md) · [Illustrated note](results/star-kayles/note.pdf) · [Puzzle](results/star-kayles/puzzle.png) · [Solver](results/star-kayles/kayles.py) · [Prior work](results/star-kayles/STATUS.md)

**Partial result on Conjecture 2 of Beideman, Bowen and Müyesser.** A turn removes any nonempty set of edges meeting at a vertex. With six short spokes the losing tail lengths are 34, 43, 46, then 70 and every twelfth length thereafter. Every other spoke count has only finitely many losses.

**✅ Lean verified.** [The proof](results/star-kayles/lean/Audit.lean) covers every star winner, the 15 winning cuts at 58, exact periods through seven spokes and periodicity of each fixed value separately. The [finite memory argument](results/star-kayles/PROOF.md#5-a-fixed-graph-with-one-growing-path) applies to any fixed graph with a growing path. The graph reduction is on paper.

**Separate computation.** [Two programs](results/star-kayles/PROOF.md#6-the-larger-finite-certificates) certify the full values are eventually periodic through 4,096 spokes. At 76 spokes the [least period changes](results/star-kayles/period.png) from 12 to 48. A common period for all values at each arbitrary fixed spoke count remains open here.

### 15. [Blue Pins](results/blue-pins/)

[Proof](results/blue-pins/PROOF.md) · [Illustrated note](results/blue-pins/note.pdf) · [Puzzle](results/blue-pins/puzzle.png) · [Solver](results/blue-pins/blue.py) · [Scope](results/blue-pins/STATUS.md)

**Two counterexamples to stronger claims suggested by the star problem.** A row with five blue pins in every 120 has unbounded values and an eventual six-step cycle of winners. On 120,000 pins a single move wins out of 10,000. In a second game with every cut allowed, bounded periodic extra options still permit unbounded values. Both games are variants we introduced. The original conjecture for stars remains unresolved here.

**✅ Lean verified.** [The proof](results/blue-pins/lean/Audit.lean) checks both recurrences and their normal-play interpretation, including the [winning openings](results/blue-pins/lean/Together.lean) for any list of whole rows. The winning moves correspond exactly to Nim moves on the block counts.

### 16. [Two stars and five extra edges](results/spokes/)

[Proof](results/spokes/PROOF.md) · [Illustrated note](results/spokes/note.pdf) · [Puzzle](results/spokes/puzzle.png) · [Solver](results/spokes/graph.py) · [Prior work](results/spokes/STATUS.md)

**What happens when the spoke count increases?** Attach leaves to any fixed vertex of any finite graph. In Graphical Nim the value minus the number attached eventually repeats. The same holds for any fixed finite game with an extra pile that can be reduced alongside a prescribed subset of moves.

**✅ Lean verified.** [The proof](results/spokes/lean/Audit.lean) includes a finite stopping rule, the sharp lower bound for paths and the [complete winning moves](results/spokes/twins.py) on two equal stars, one with a five-edge tail. Twelve is the only positive size with [just one winning cut](results/spokes/answer.png).

**Separate computation.** [Two programs](results/spokes/PROOF.md#6-certifying-the-larger-table) give least additive period 2,048 at each tail length from 144 to 2,048. This varies the opposite parameter from the published Star Kayles conjecture.

### 17. [Move one leaf](results/tree-values/)

[Proof](results/tree-values/PROOF.md) · [Size theorem](results/tree-values/SIZE.md) · [Puzzle](results/tree-values/puzzle.png) · [Illustrated note](results/tree-values/note.pdf) · [Solver](results/tree-values/layers.py) · [Prior work](results/tree-values/STATUS.md)

**Can every game value occur on a tree?** Yes. Diameter four suffices and diameter three gives values at most two. With every vertex within two steps of a hub, a value $k\ge4$ requires at least $k(k-1)/2+2$ vertices. [Seven](results/tree-values/seven.png) is the only value giving equality.

**✅ Lean verified.** [The proofs](results/tree-values/lean/Audit.lean) cover the two tree descriptions, the bound and its unique equality shape, and a pair differing in one leaf with just one winning opening, even at [one million dots](results/tree-values/million.png). The diameter reduction is on paper. [Two programs](results/tree-values/README.md#reproduce) independently checked every centered profile through 32 vertices.

### 18. [Draw one line](results/linear-values/)

[Solution](results/linear-values/PROOF.md) · [Tree bound](results/linear-values/TREES.md) · [Puzzle](results/linear-values/puzzle.png) · [Illustrated note](results/linear-values/note.pdf) · [Graph builder](results/linear-values/build.py) · [Prior work](results/tree-values/STATUS.md)

**Can a cycle save dots?** One of ten lines balances three coins. Six dots suffice, while trees need seven. Those minimum sizes are [computational results](results/linear-values/verify.py).

**✅ Lean verified.** [The proofs](results/linear-values/lean/Audit.lean) check the puzzle, a graph of value $k\ge1$ on at most $310k$ vertices and lower bounds on every tree. At $k\ge2^{64}$ at least $k+12$ dots are saved. An [adjustable inequality](results/linear-values/lean/Growth.lean) implies a lower bound of order $k\log k\log\log k$ on trees.

### 19. [Seven moves, seven answers](results/thin-trees/)

[Proof](results/thin-trees/PROOF.md) · [Puzzle](results/thin-trees/puzzle.png) · [Illustrated note](results/thin-trees/note.pdf) · [Calculator](results/thin-trees/arms.py) · [Prior work](results/thin-trees/STATUS.md)

**Can each of a million moves win for a different pile?** Yes. After the center of a tree is marked, use arms of doubling lengths. Twenty arms give 1,048,575 different winning choices as the pile varies.

**✅ Lean verified.** [The proof](results/thin-trees/lean/Audit.lean) covers any number of arms, a sharp rule for adding a chain to a game, and all blank values at maximum degree three. A [separate census](results/thin-trees/README.md#verify-the-census) finds just [one tree](results/thin-trees/sixteen.png) worth eight among 32,508 shapes through size 16.

### 20. [One letter changes the winner](results/hidden-values/)

[Play offline](results/hidden-values/play.html) · [Proof](results/hidden-values/PROOF.md) · [Puzzle](results/hidden-values/puzzle.png) · [All edits](results/hidden-values/edits.png) · [Illustrated note](results/hidden-values/note.pdf) · [Calculator](results/hidden-values/cards.py) · [Prior work](results/hidden-values/STATUS.md)

**Ten cards, one coin, 1,024 moves.** Only taking the blank and A together wins. Change one letter and no move wins. The same rule handles one coin for any deck. If you can cross out every letter, three counts give the entire value.

**✅ Lean verified.** [The proof](results/hidden-values/lean/Audit.lean) covers every winning move in the one-coin game, the full formula when all letters erase, and the number of edits that flip the winner at every size. The [full table of edited values](results/hidden-values/EDITS.md) has a separate written argument and two finite checks.

### 21. [A million coins](results/wide-trees/)

[Puzzle](results/wide-trees/puzzle.png) · [Answer](results/wide-trees/answer.png) · [Proof](results/wide-trees/PROOF.md) · [Illustrated note](results/wide-trees/note.pdf) · [Lean lemmas](results/wide-trees/lean/Audit.lean) · [Python](results/wide-trees/verify.py)

**Exact degree bound.** Every degree limit d ≥ 3 permits precisely the blank LinkStones tree values from zero through 2ᵈ. A path through four branching points preserves any chosen opening value under arbitrary continuation. One can prescribe the exact number of occurrences of each label in the top quarter for d ≥ 4. The forest construction and gate calculations are formalized. The assembly on a common path and the final graph argument are given in writing.

### 22. [One more counter](results/three-piles/)

[Puzzle](results/three-piles/puzzle.png) · [Play offline](results/three-piles/play.html) · [Proof](results/three-piles/PROOF.md) · [Illustrated note](results/three-piles/note.pdf) · [Lean](results/three-piles/lean/Audit.lean) · [Source](results/three-piles/STATUS.md)

**All three-pile values.** In slow Moore Nim with three piles and up to three selections, five reductions give a formula for every triple of nonnegative integers. The value is seven precisely when the smallest pile is odd, both others are even and the largest exceeds the other two together. A separate bank of six coins turns this into a puzzle with two unique wins separated by a loss.

### 23. [One coin, nine ways](results/pile-codes/)

[Puzzle](results/pile-codes/puzzle.png) · [Play offline](results/pile-codes/play.html) · [Pattern](results/pile-codes/pattern.png) · [Proof](results/pile-codes/PROOF.md) · [Illustrated note](results/pile-codes/note.pdf) · [Lean](results/pile-codes/lean/Audit.lean) · [Source](results/pile-codes/STATUS.md)

**Winning moves and Pascal's triangle.** Start with singletons. Add any number of piles, each one above the running total. Below the final total, every binomial coefficient repeats in a block whose width doubles per extra pile, with one empty selection removed at the end. A second theorem identifies the score one step below the earlier doubling threshold whenever exactly one pile is odd.

### 24. [It worked until 173](results/four-pile-exception/)

[Puzzle](results/four-pile-exception/puzzle.png) · [Play offline](results/four-pile-exception/play.html) · [All replies](results/four-pile-exception/answer.png) · [Proof](results/four-pile-exception/PROOF.md) · [Illustrated note](results/four-pile-exception/note.pdf) · [Lean](results/four-pile-exception/lean/Audit.lean) · [Scope](results/four-pile-exception/STATUS.md)

**A counterexample at 173 counters.** The fifteen pile selections on 15, 38, 56, 64 reach all scores 0 through 14 even though 64 is smaller than the other three combined. At 23, 56, 67, 93 three piles are odd. Lean checks both counterexamples and families of higher-dimensional examples. Two independent enumerations check the first totals, 173 and 239.

### 25. [One pile tests the whole range](results/auxiliary-nim/)

[Proof](results/auxiliary-nim/PROOF.md) · [Lean](results/auxiliary-nim/lean/Audit.lean) · [Source and scope](results/auxiliary-nim/STATUS.md)

**Auxiliary Nim, Conjecture 3.** Reduce the last pile modulo the first power of two above the middle pile bound. If the remainder is zero, every auxiliary size works. Otherwise the distance to the next strictly larger power of two is the precise threshold. The largest power of two at most the remainder is a witness for every smaller size.

### 26. [Why the third stone matters](results/setnim-covers/)

[Proof](results/setnim-covers/PROOF.md) · [Lean](results/setnim-covers/lean/Audit.lean) · [Source and scope](results/setnim-covers/STATUS.md)

**SetNim, Open Problem 1.** The algebraic characterization follows from Horrocks (2010). A sharp finite test uses only positions up to the size of the largest minimal forbidden set. A [classifier](results/setnim-covers/classify.py) exhibits a legal move between two sums when the test fails.

### 27. [When is adding one everywhere unique?](results/setnim-boundary/)

[Proof](results/setnim-boundary/PROOF.md) · [Lean](results/setnim-boundary/lean/Audit.lean) · [Source and scope](results/setnim-boundary/STATUS.md)

**SetNim, Open Problem 2.** Check whether a lift can move between boundary losses, then look for a two-coloring compatible with the games obtained by deleting each pile. These conditions are exact. They give a finite test when every deletion has additive losses.

### 28. [Take one from three](results/six-piles/)

**Chikin, Gurvich, Knop, Paterson and Vyalyi, Section 2.** Take one counter from each of three nonempty piles among six. If the total leaves zero or one upon division by three, adding two to each of the three largest piles preserves the winner. The [proof](results/six-piles/PROOF.md) also lists every sorted addition that works on each input remainder.

**✅ Lean verified.** [Answer](results/six-piles/lean/Answer.lean) proves both cases. [AllInputs](results/six-piles/lean/AllInputs.lean) gives the classification. [Minimal](results/six-piles/lean/Minimal.lean) proves the authors’ example at 38 counters is the first possible failure.

### 29. [The two ways to take seven](results/nim-transfer/)

[Proof](results/nim-transfer/PROOF.md) · [Lean](results/nim-transfer/lean/Audit.lean) · [Source and scope](results/nim-transfer/STATUS.md)

**SetNim, Open Problem 3 and Auxiliary Nim, Question 1.** The [solver](results/nim-transfer/solve.py) handles a path of three piles and a separate pile. One bounded end gives a single table of diagonal rays even when the remaining piles are unbounded. A finite matrix power describes the three-pile value.

### 30. [A clock for any number of Nim heaps](results/many-heaps/)

[Proof](results/many-heaps/PROOF.md) · [Lean](results/many-heaps/lean/Audit.lean) · [Source and scope](results/many-heaps/STATUS.md)

**Auxiliary Nim, Question 2.** One onset and period work across every auxiliary size and every fixed list of bounded total. The [solver](results/many-heaps/many.py) computes the least eventual period of each individual row. The proof also works with an arbitrary fixed game of finite depth.

### 31. [One stone turns zero into n + 3](results/one-stone/)

[Proof](results/one-stone/PROOF.md) · [Lean](results/one-stone/lean/Audit.lean) · [Source and scope](results/one-stone/STATUS.md)

**Selective compounds, Question 5.** A criterion using kernels on the original game graphs, an exact formula for games with just two ordinary values, and a counterexample to every finite list of heap tests. [The reduction](results/one-stone/COMPUTABILITY.md) classifies the decision problem even with only one legal move.

### 32. [Same total, different winner](results/seven-piles/)

**Exact slow 2-Nim on seven piles.** Two boards have the same sum and the same ordered list of parities. One has three winning openings and the other has none. The [proof](results/seven-piles/PROOF.md) works for infinitely many boards. In the six-pile Moore game, adding two to the largest pile preserves the outcome once it holds at least the sum of the others minus three. The bound is sharp.

**✅ Lean verified.** [Challenge](results/seven-piles/lean/Challenge.lean) proves every opening in the puzzle family. [Classify](results/seven-piles/lean/Classify.lean) characterizes every sorted addition in the even-subtotal range and restricts global shifts.

### 33. [How long can you hold out?](results/shortest-play/)

**How long can the losing player delay defeat?** On six nonempty piles, exactly one family of losing boards attains the unrounded lower bound. Start with four ones, a two and an odd pile of at least three. The [pairing strategy](results/shortest-play/PROOF.md) works for every such board.

**✅ Lean verified.** [Answer](results/shortest-play/lean/Answer.lean) gives the full test for equality at the rounded bound, including zeros and winning boards. [Consequences](results/shortest-play/lean/Consequences.lean) links the test to the seven-pile game. The [shift theorem](results/shortest-play/SHIFTS.md) restricts how universal additions can change game length.

### 35. [Longest generalized Zeckendorf games](results/zeckendorf/)

[Proof](results/zeckendorf/PROOF.md) · [Lean](results/zeckendorf/lean/Audit.lean) · [Source and scope](results/zeckendorf/STATUS.md)

**Generalized Zeckendorf game, §3 extension question.** Any split is safe, followed on a stable board by the lowest legal combine. Every longest play reorders through the same lazy board. With 15 coins it can miss that board in its original order.

### 36. [Every turn between the extremes](results/tribonacci/)

[Proof](results/tribonacci/PROOF.md) · [Lean](results/tribonacci/lean/Audit.lean) · [Source and scope](results/tribonacci/STATUS.md)

**Baird-Smith et al., Conjecture 3.5.** Each proper split costs exactly one extra turn. From units every feasible length occurs in a single interval. Starting with coins in other boxes can leave arbitrarily large gaps.

### 37. [Five ones and a mountain](results/pass-length/)

**How many times do you take two?** Start with five singletons and one pile of 1,000,001. The first player wins in 1,000,003 turns. Exactly three turns take two counters. The [proof](results/pass-length/PROOF.md) works by reducing the largest pile to three.

**✅ Lean verified.** [Sharp](results/pass-length/lean/Sharp.lean) proves that for any number of piles, adding two to a largest pile adds exactly two turns once it holds at least the total outside it minus three. A [general game graph theorem](results/pass-length/GRAPH.md) gives separate sharp thresholds for the winner and the length.

### 38. [One coin can escape the main branch](results/branches/)

[Proof](results/branches/PROOF.md) · [Lean](results/branches/lean/Audit.lean) · [Source and scope](results/branches/STATUS.md)

**Multi-branch Zeckendorf game, §3 extension question.** Every longest play has the ordinary move counts and can be reordered through the lazy expansion while retaining all labels. The exceptional root move changes the count of labeled combining vectors from m to m².

### 39. [Either player can prevent all splits](results/no-split/)

[Proof](results/no-split/PROOF.md) · [Lean](results/no-split/lean/Audit.lean) · [Source and scope](results/no-split/STATUS.md)

**Bołdyriew et al., Conjecture 6.7.** An invariant on the number of smaller coins proves the strategy for either seat. Player 1 wins at indices 2, 3, 4 and 7 modulo 8. Player 2 wins at the others.

### 40. [The constant behind 0.6601](results/combine-constant/)

[Proof](results/combine-constant/PROOF.md) · [Lean](results/combine-constant/lean/Audit.lean) · [Source and scope](results/combine-constant/STATUS.md)

**Bołdyriew et al., §7.** Exact value and integer enclosures for the asymptotic slope. The largest discrepancy below the next denomination is $r-\log r+C+O(1/r)$. Lean checks the finite bounds and exact maximizers for rational approximants. The series and limiting arguments are written.

### 41. [Every possible length of the nonconstant game](results/variable-game/)

[Proof](results/variable-game/PROOF.md) · [Lean](results/variable-game/lean/Audit.lean) · [Source and scope](results/variable-game/STATUS.md)

**Bołdyriew et al., §7.** Take any split, otherwise the lowest combine. Every longest play has the same move counts. The endpoint algorithms take a linear number of digit operations. Arbitrary boards can miss one length at a time.

### 44. [The winner for every nonconstant game from units](results/all-starts/)

[Proof](results/all-starts/PROOF.md) · [Lean](results/all-starts/lean/Audit.lean) · [Source and scope](results/all-starts/STATUS.md)

**Bołdyriew et al., §7.** Flip the minimum-length parity just when the greedy word has one unit and its next occupied index is 5, 9, 13, … . A single choice between two legal combines forces the correction. Lean proves the classification and the strategy for all unit starts.

### 45. [Sharp winner thresholds for uniform Zeckendorf games](results/winner-thresholds/)

[Proof](results/winner-thresholds/PROOF.md) · [Lean](results/winner-thresholds/lean/Audit.lean) · [Source and scope](results/winner-thresholds/STATUS.md)

**Miller, Sosis and Ye, §5.** Determine both players’ outcomes at every start and the last failure of the eventual parity rule. A choice between moves at the fourth denomination fixes all larger starts. Lean proves the full classification.

### 47. [Sharp multiplayer Zeckendorf cutoffs](results/multiplayer/)

[Proof](results/multiplayer/PROOF.md) · [Lean](results/multiplayer/lean/Audit.lean) · [Source and scope](results/multiplayer/STATUS.md)

**Miller, Sosis and Ye, §5.** Determine all forcing seats for $p\ge c+2$ and the least threshold beyond which no player can force the final move. A second interval appears only for $p=c+2$ and $c\ge2$. Lean verifies both conclusions.

### 48. [A team wins at the printed cutoff](results/team-bound/)

[Proof](results/team-bound/PROOF.md) · [Lean](results/team-bound/lean/Audit.lean) · [Source and scope](results/team-bound/STATUS.md)

**Miller, Sosis and Ye, Theorem 1.9 as printed.** With six teams of two and $c=4$, play ends after three forced moves at the stated cutoff. Four teams of two also give a win with choices. Lean verifies both examples and an unbounded family for every fixed team size.

### 50. [A corrected team bound](results/team-repair/)

[Proof](results/team-repair/PROOF.md) · [Lean](results/team-repair/lean/Audit.lean) · [Source and scope](results/team-repair/STATUS.md)

**Miller, Sosis and Ye, Theorem 1.9 and §5.** The two ways to reach a board one team apart force growth in the second box when opponents are short of turns. Lean verifies the corrected theorem for arbitrary team size, including extra initial tokens.

### 52. [Two allies against everyone else](results/two-allies/)

[Proof](results/two-allies/PROOF.md) · [Lean](results/two-allies/lean/Audit.lean) · [Source and scope](results/two-allies/STATUS.md)

**Miller, Sosis and Ye, Theorem 1.10 and §5.** The sharp cutoffs for two allies against all other players are 13 or 8 for Fibonacci, 11 for Tribonacci and 12 for longer recurrences. Lean proves the large-start bounds. Two finite game checks settle the rest.

### 55. [Can you make me lose at Chomp?](results/chomp/)

[Puzzle](results/chomp/puzzle.png) · [Illustrated note](results/chomp/note.pdf) · [Proof](results/chomp/PROOF.md) · [Lean](results/chomp/lean/Audit.lean) · [Python](results/chomp/verify.py) · [Scope](results/chomp/STATUS.md)

**Negative answer to [Garg, §8 question 1](https://arxiv.org/pdf/2604.25952v2#page=9).** Start with rows of 9, 8 and 6 squares. A single bite wins against all seven possible last rows. For every width $a\ge3$, at most $\lfloor a^2/4\rfloor+2$ of the $(a+1)(a+2)/2$ prefixes can be completed to losing boards. More than half fail even among positive, strictly decreasing prefixes.

**✅ Lean verified.** Both majority bounds and the counterexample families follow from the legal moves. A [separate finite-state check](results/chomp/PERIOD.md) proves an exact period of 96 for one extension question.

### 56. [Five players, three against two](results/five-players/)

[Proof](results/five-players/PROOF.md) · [Lean](results/five-players/lean/Final.lean) · [Win lists](results/five-players/WINS.md) · [Sources](results/five-players/STATUS.md)

**What changes at five players?** The least cutoffs for the team of three are 11, 28 and 62 for $k=1,2,3$ and $c=1$. In the Fibonacci game, players 3 and 5 cannot force a win together at any playable start. Lean checks these statements. Two computations also give the full win lists for each pair.

### 57. [Which row wins?](results/chomp-growth/)

[Illustrated note](results/chomp-growth/note.pdf) · [Proof](results/chomp-growth/PROOF.md) · [Lean](results/chomp-growth/lean/Audit.lean) · [Python](results/chomp-growth/verify.py) · [Prior work](results/chomp-growth/STATUS.md)

**Two growth bounds for three-row Chomp.** For any fixed margin $M$, a positive fraction of indices have $D(q)>1.621q+M$. A separate positive fraction have $A(q)>0.382q+M$, where $A(q)$ counts the winning bottom-row openings up to width $q$. Lean proves both frequency estimates from the moves. The limits suggested in 2005 remain open here.

### 58. [Eleven losing shapes](results/eleven/)

[Proof](results/eleven/PROOF.md) · [Lean](results/eleven/lean/Audit.lean) · [Python](results/eleven/verify.py) · [Prior work](results/eleven/STATUS.md)

**How many losing shapes fit under a row budget?** If the shorter two rows together have at most nine squares more than the top row, width 63 has thirteen losing shapes. Every width from 64 on has exactly eleven. The same proof settles an [explicit diagonal estimate](results/eleven/STATUS.md).

### 59. [Chomp with hidden rows](results/hidden-rows/)

[Puzzle](results/hidden-rows/puzzle.png) · [Solution](results/hidden-rows/answer.png) · [Illustrated note](results/hidden-rows/note.pdf) · [Proof](results/hidden-rows/PROOF.md) · [Lean](results/hidden-rows/lean/Audit.lean) · [Prior work](results/hidden-rows/STATUS.md)

**Can you choose the winning row before you see the bar?** If each shorter row is missing at most $g$ squares from the right and $1663g<p+1579$, choose the row from the top length $p$ and the square from the middle length. The proof puts a uniform linear bound on every losing board and separates the three-row diagonal from slopes $3/2$ and $2$ up to additive constants.

### 60. [Eight cards, 480 turns](results/eight/)

[Puzzle](results/eight/puzzle.png) · [Three clocks](results/eight/clocks.png) · [Answer](results/eight/answer.png) · [Illustrated note](results/eight/note.pdf) · [Example](results/eight/EXAMPLE.md) · [Theorem](results/eight/PROOF.md) · [Lean](results/eight/LEAN.md) · [Prior work](results/eight/STATUS.md)

**How can a rule that repeats every eight turns force a 480-turn pattern?** Three independent schedules have lengths 32, 24 and 40. The example exceeds the printed 336 bound even after allowing a full rotation. Maximizing over cycle lengths with a sum **at most** the available space, with rotation included separately, gives the sharp general bound.

### 61. [When does three-row Chomp start repeating?](results/chomp-periods/)

[Proof](results/chomp-periods/PROOF.md) · [Lean](results/chomp-periods/lean/Audit.lean) · [Python](results/chomp-periods/verify.py) · [Prior work](results/chomp-periods/STATUS.md) · [Order and growth](results/chomp-periods/STARTS.md) · [Experiments](results/chomp-periods/experiment/)

**How long must one wait before the losing boards become predictable?** For the first $n$ bottom lengths, the delay is at most $2n+n^6P$ for every eventual common period $P$. Bounding the period by permutation orders gives an asymptotic improvement over the earlier closed-form bounds for both quantities. A separate count detects exactly when consecutive starting rows switch order. It leaves the question of whether this ever happens open.

### 62. [You know the period. Where does it start?](results/two-chains/)

[Proof](results/two-chains/PROOF.md) · [Lean](results/two-chains/lean/Audit.lean) · [Python](results/two-chains/verify.py) · [Prior work](results/two-chains/STATUS.md) · [The constructive case](results/two-chains/FORMULAS.md) · [Post](results/two-chains/POST.md)

**The shortest eventual period is four in every game.** The order comparisons and the unique losing answer at each index are primitive recursive. No program can uniformly bound the start of repetition or even semidecide that four works from zero. Lean proves this for ordinary losing positions on two chains with a separate pile of three. The written companion explains why a symbolic search does work when the input consists of formulas in a decidable theory.

## Numeration and probability

### 42. [Gaussian summand counts and a one-third gap law](results/digit-laws/)

[Proof](results/digit-laws/PROOF.md) · [Lean lemmas](results/digit-laws/lean/Audit.lean) · [Source and scope](results/digit-laws/STATUS.md)

**Bołdyriew et al., §§4 and 7.** A weighted matching makes the remaining digits independent. Exact counts at every gap size lead to a factorial tail. Lean checks the finite identities and the one-third bound. The Gaussian and limiting distribution proofs are written.

### 43. [One more pile](results/more-piles/)

**Can two more counters shorten a game by 1,996 turns?** With a limit of 1,000 piles per turn, games with 1,000, 1,001 and 1,002 pairs last 2,000, four and 2,002 turns. The second player wins all three. See the [elementary proof](results/more-piles/) and [four puzzle cards](results/more-piles/note.pdf).

**✅ Lean verified.** [Theorems](results/more-piles/lean/Audit.lean) cover every cap k ≥ 2. Four counts and the total determine the length through 3k+2 counters. Adding two to a largest pile of size n adds two turns when the other piles total at most n+2k−1. Both cutoffs are [sharp](results/more-piles/PROOF.md).

### 46. [The last false start](results/diagonal-period/)

**When does a block start repeating forever?** In the [million-counter puzzle](results/diagonal-period/puzzle.png) the first such index is 999,999. Every rational line of positive slope eventually repeats, but no uniform starting bound works even on parallel lines. This answers [Problem 58 of Larsson, Saha and Yokoo, v4](https://arxiv.org/pdf/2307.12458v4#page=30) in the negative.

**✅ Lean verified.** The [proof](results/diagonal-period/PROOF.md) covers a family of games with extra moves and gives all possible starts and periods on every diagonal with nonnegative intercept. See the [four cards](results/diagonal-period/note.pdf) and [scope note](results/diagonal-period/STATUS.md).

### 49. [The 2,027-counter game](results/nested-colors/)

**Which of eleven moves wins?** With 1,002 red and 1,025 blue counters, take one to four, at most two red. The only winning opening takes two of each. The [nine-point strategy](results/nested-colors/) wins on turn 895. Repainting four reds blue gives the other player the win on turn 894.

**✅ Lean verified.** [The general result](results/nested-colors/PROOF.md) gives an exact length, a winning strategy and all additions preserving the winner for arbitrary nested limits. A separate pile breaks the symmetry for three colors. See the [puzzle cards](results/nested-colors/note.pdf).

### 51. [How much gold?](results/gold-pile/)

**Which extra pile beats six red and two blue?** Take one to four counters with at most two red, or take any positive amount from a separate gold pile. Only eight gold counters give the second player the win. The [three-row grid](results/gold-pile/grid.png) gives an elementary solution.

**✅ Lean verified.** The [proof](results/gold-pile/PROOF.md) gives the full Sprague-Grundy function for all positive red and total limits with red limit at most the total. It includes a winning move, the sharp maximum and every mix attaining it. See the [puzzle cards](results/gold-pile/note.pdf).

### 53. [The 121-board trap](results/height-test/)

**How much evidence suffices?** A game passes [121 checks](results/height-test/grid.png) and fails one step later. For any number of piles, testing a divisibility rule through one unit beyond the move cap certifies the whole game.

**✅ Lean verified.** The [proof](results/height-test/PROOF.md) also forces every nim-value. It covers unequal unit sizes and gives a sharp family for every cap of at least two. See the [puzzle cards](results/height-test/note.pdf).

### 54. [Cross out 80 moves](results/all-piles/)

**How many moves can you erase?** Take one to ten red counters and one to nine blue. Exactly 45 ten-move lists preserve the winner for all boards, and no shorter list does. See the [puzzle](results/all-piles/note.pdf).

**✅ Lean verified.** The [general theorem](results/all-piles/PROOF.md) gives the full nim-value, the necessary amounts and the order criterion for all optimal lists, for any number of piles with distinct or equal limits. A set-partition argument counts the lists.

## Partitions

### 4. [Moving one square among any number of staircases](results/staircases/)

[General proof](results/staircases/MANY.md) · [Two-shape proof](results/staircases/PROOF.md) · [Illustrated note](results/staircases/note.pdf) · [Lean](results/staircases/Many.lean) · [Python](results/staircases/verify.py) · [Prior solutions](results/staircases/STATUS.md) · [Search for the extension](results/staircases/EXTENSION-STATUS.md)

**Extension of Conjecture 6.1.** Split squares among any positive number of Ferrers diagrams, keep the arrangements with the most distinct row lengths, and connect two when moving one square turns one into the other. Growing every arrangement by a reversible rule preserves the graph except when one more square would raise the best score. In that case the proof counts exactly which connections disappear.

**✅ Lean verified.** `many_result` in [Many.lean](results/staircases/Many.lean) proves the general theorem. [Staircases.lean](results/staircases/Staircases.lean) proves all four parts of the original conjecture.

**Prior work.** Blake Stone, Matthew Eucaristo and Infinilux [solved the two-shape conjecture earlier](results/staircases/STATUS.md). The proof here was found independently.
