# The Randić index is not controlled by rank and the largest eigenvalue

[Proof](PROOF.md) · [Two graphs for all four refutations](HUBS.md) · [Lean refutations](../../formal/Cazenave/RankBoundsAnswer.lean) · [Lean bounds](../../formal/Cazenave/RankReplacement.lean) · [Python check](verify.py) · [Source and prior work](SOURCES.md)

**Four proposed bounds are false.** The [Duhamel–Cazenave archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip) lists these as open for every connected simple graph on at least two vertices. Here $`R=\sum_{uv\in E}(d_ud_v)^{-1/2}`$ is the Randić index, $`q`$ the rank of the adjacency matrix, $`\rho`$ its largest eigenvalue, $`\mu`$ the largest Laplacian eigenvalue and $`D`$ the diameter.

| Entry | Proposed bound | Vertices in our counterexample | $`R`$ | Right side |
| ---: | :--- | ---: | ---: | ---: |
| 481680 | $`R\le q^2+\mu`$ | 602 | more than 300 | less than 258 |
| 477903 | $`R\le2^q+\mu`$ | 602 | more than 300 | less than 286 |
| 501180 | $`R\le(q+\rho)^{\sqrt2}`$ | 1,039 | at least 497 | less than 497 |
| 2322190 | $`R\le D(q+\rho)`$ | 193 | more than 88 | less than 80 |

**The first graph.** Take three copies of the complete bipartite graph $`K_{100,100}`$. Between consecutive copies add one new vertex, joined to every vertex on the first side of both copies. This graph has 602 vertices and rank 6, and it breaks both of the first two bounds.

**Why it works.** Vertices with the same neighbors add nothing to the rank. So a chain of $`s`$ large bipartite blocks keeps rank $`2s`$ however large the blocks are, while $`R`$ is about $`sk`$ and $`\mu`$ is about $`2k`$ for blocks $`K_{k,k}`$. Once $`s\ge3`$ the gap $`R-\mu`$ grows without limit.

**What is true instead.** For every connected graph,

```math
R\le\frac{\lfloor q/2\rfloor}{2}\,\mu
\qquad\text{and}\qquad
R\le\lfloor q/2\rfloor\rho\le\frac{q\rho}{2}\le\frac{(q+\rho)^2}{8}.
```

The coefficients of both $`\mu`$ and $`\rho`$ are best possible at every fixed rank. Rounding down saves $`\rho/2`$ at odd ranks. Any smaller quadratic constant than $`1/8`$ fails at every sufficiently large rank. With any exponent below 2 no constant works for all graphs. The first bound shows that $`R\le\mu`$ holds up to rank 5, so rank 6 is the first place where the first two entries’ correction terms are needed. There, no correction depending on $`q`$ alone can work.

**When equality holds.** For the first bound the only examples are complete bipartite or tripartite graphs with equal part sizes. For $`R=\lfloor q/2\rfloor\rho`$, every complete bipartite graph works and these are all the examples. Only a four-cycle and a star with four leaves attain the quadratic bound.

## Check it

From the repository root, run

```sh
python -B results/randic-rank/verify.py
python -B verify.py --cazenave
```

The [checker](verify.py) uses exact rational arithmetic and only the standard library. It confirms the rank of each graph, bounds each eigenvalue and compares the two sides. It also tests the corrected bounds and equality cases on every connected labelled graph with two to five vertices. See the [proof](PROOF.md) for sharpness and equality.

The second command needs [Mathlib](../../formal/). Lean proves the [universal bounds](../../formal/Cazenave/RankCeilings.lean), [sharpness at every rank and the rank-six threshold](../../formal/Cazenave/RankOptimal.lean), the [equality cases](../../formal/Cazenave/RankAttained.lean), and all four refutations. It uses the same 602-vertex graph for the first two and one [16,447-vertex graph](HUBS.md) for the other two. The 1,039- and 193-vertex examples in the table are checked separately in Python.

[Back to the catalogue](../../CONTENTS.md)
