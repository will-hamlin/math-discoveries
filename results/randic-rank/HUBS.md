# Two graphs disprove four Randić index bounds

[Questions](README.md) · [Lean statement](../../formal/Cazenave/RankBoundsQuestion.lean) · [Lean proof](../../formal/Cazenave/RankBoundsAnswer.lean) · [Independent check](verify.py)

The same construction works twice. With 602 vertices it breaks both
bounds involving the largest Laplacian eigenvalue. With 16,447 vertices
it breaks both bounds involving the largest adjacency eigenvalue.

## Draw the graph

Take one central block and $`s`$ outer blocks. Each is a complete bipartite
graph with $`k`$ vertices on each side, called X and Y. For each outer
block add a single connector. Join it to all X vertices in that block
and all X vertices in the central block. Add no other edges.

With two outer blocks this is the three-block chain in the original
[proof](PROOF.md). In general there are $`2k(s+1)+s`$ vertices.

* **Distances.** From one fixed central X vertex, every connector is one
  step away. Every X vertex is at most two steps away, via either a
  connector or a central Y vertex. One more step reaches any Y vertex.
  The graph is connected and its diameter is at most six.
* **Rank.** In the rectangular matrix from X vertices to all other
  vertices, the rows within a block are identical. It therefore has rank
  at most $`s+1`$. The full adjacency matrix uses that rectangle and its
  transpose, so its rank $`q`$ is at most $`2(s+1)`$.
* **Index.** Every original edge has endpoint degrees at most $`k+s`$.
  There are $`(s+1)k^2`$ such edges. Each contributes at least $`1/(k+s)`$.
  Ignoring the positive contributions from the connectors gives

```math
R\ge\frac{(s+1)k^2}{k+s}.
```

Lean verifies the [distances and rank](../../formal/Cazenave/HubGraph.lean),
[neighbor counts](../../formal/Cazenave/HubSums.lean) and
[edge sum](../../formal/Cazenave/HubIndex.lean).

## Entries 481680 and 477903

Set $`s=2`$. Give every connector weight 10 and every other vertex weight 1.
To bound the largest Laplacian eigenvalue $`\mu`$, take an eigenvector $`f`$
and a vertex $`v`$ maximizing $`|f(v)|/w(v)`$. The eigenvalue equation and
the triangle inequality give

```math
\mu \le \frac{\sum_{u\sim v}(w(v)+w(u))}{w(v)}.
```

For an X vertex the right side is at most $`2k+22`$. For a Y vertex it
is $`2k`$. For a connector it is $`22k/10`$. For $`k\ge100`$ all three are at
most $`11k/5+2`$. The index estimate gives $`R\ge3k-6`$, so

```math
R-\mu\ge\frac45 k-8.
```

At $`k=100`$ the gap is at least 72. Since $`q\le6`$, both $`q^2\le36`$ and
$`2^q\le64`$ are too small. Increasing $`k`$ makes the gap grow without
bound while the rank stays at most six.

[Weighted eigenvalue lemma](../../formal/Cazenave/HubSpectral.lean) ·
[Linear gap and first two refutations](../../formal/Cazenave/HubFirst.lean)

## Entries 501180 and 2322190

Set $`s=63`$ and $`k=128`$. The maximum degree is 256, so the largest
adjacency eigenvalue $`\rho`$ is at most 256. Now $`q\le128`$, giving
$`q+\rho\le384`$, while $`R\ge64\cdot128^2/191>5400`$.

The diameter bound gives $`D(q+\rho)\le6\cdot384<5400`$. For the other
bound, $`\sqrt2<10/7`$ and $`384^{10}<5400^7`$. Hence
$`(q+\rho)^{\sqrt2}<5400`$ too. The [formal proof](../../formal/Cazenave/HubSecond.lean)
uses the integer comparison directly.

The smaller examples of orders 1,039 and 193 in the [original argument](PROOF.md)
remain useful for checking each inequality separately.

## Reproduce

From the repository root, run `python -B results/randic-rank/verify.py`
to check the two graphs using rational bounds. After the
[Mathlib setup](../../formal/README.md#randić-index-bounds), run
`python -B verify.py --cazenave` to check the Lean proofs and axiom reports.
