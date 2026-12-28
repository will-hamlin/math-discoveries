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
