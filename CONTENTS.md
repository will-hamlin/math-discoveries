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

## Combinatorial games

### 3. [Exactly half the openings win at 8 × 8 LinkStones](results/linkstones/)

[Explanation](results/linkstones/README.md) · [Illustrated note](results/linkstones/note.pdf) · [Lean](results/linkstones/lean/All.lean) · [Python](results/linkstones/verify.py) · [Source and literature check](results/linkstones/STATUS.md)

**Answer to an open question.** Oginuma and Shinoda ask who wins LinkStones on an ordinary 8 × 8 board. The first player can force a win from exactly 32 of the 64 squares. All four corners win, every other edge square loses, and all but eight interior squares win.

**✅ Lean verified.** `LinkStones.all_openings` classifies every opening and proves the count. `LinkStones.corner` proves the corner opening from a separate table, and `LinkStones.only_c3` solves a four-square endgame.

**Computer-assisted.** Search programs found the reply tables. Lean and a separate Python checker verify them without relying on the search.

## Partitions

### 4. [Moving one square among any number of staircases](results/staircases/)

[General proof](results/staircases/MANY.md) · [Two-shape proof](results/staircases/PROOF.md) · [Illustrated note](results/staircases/note.pdf) · [Lean](results/staircases/Many.lean) · [Python](results/staircases/verify.py) · [Prior solutions](results/staircases/STATUS.md) · [Search for the extension](results/staircases/EXTENSION-STATUS.md)

**Extension of Conjecture 6.1.** Split squares among any positive number of Ferrers diagrams, keep the arrangements with the most distinct row lengths, and connect two when moving one square turns one into the other. Growing every arrangement by a reversible rule preserves the graph except when one more square would raise the best score. In that case the proof counts exactly which connections disappear.

**✅ Lean verified.** `many_result` in [Many.lean](results/staircases/Many.lean) proves the general theorem. [Staircases.lean](results/staircases/Staircases.lean) proves all four parts of the original conjecture.

**Prior work.** Blake Stone, Matthew Eucaristo and Infinilux [solved the two-shape conjecture earlier](results/staircases/STATUS.md). The proof here was found independently.
