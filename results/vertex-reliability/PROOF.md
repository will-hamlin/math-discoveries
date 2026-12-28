# The seven-vertex counterexample

**A more reliable network can have a smaller minimum vertex cut.** With independent, fair coin flips deciding which vertices survive, the best extra edge succeeds in **101 of 128** outcomes. The only edge that increases vertex connectivity succeeds in **99**. The better choice at one half is optimal even if we are free to replace the entire network, subject to keeping the same number of vertices and edges.

This refutes a necessity assertion in Oliveira, Pinheiro Junior and de Moura Brito, [*Spectral heuristics applied to vertex reliability*, §3.1.1, OPSEARCH (2026)](https://link.springer.com/article/10.1007/s12597-026-01151-9). The assertion also appears in [the preprint, p. 3, §IV-A.1](https://arxiv.org/pdf/2211.08514v1#page=3). It is part of the motivation for an algorithm. The authors do not label it a conjecture.

## What the claim requires

Start with a connected simple graph without pendant vertices. Consider every graph obtainable by adding one missing edge. If one of these graphs is **globally** most reliable at some survival probability among all connected simple graphs of the resulting order and size, the assertion requires it to have maximum vertex connectivity among the available insertions.

Vertices survive independently with probability $`p`$. The surviving vertices must be nonempty and connected using only surviving vertices. We take $`0<p<1`$ to exclude the trivial ties at the endpoints. With $`q=1-p`$ and $`S_k`$ the number of connected induced sets of $`k`$ vertices, reliability is

```math
 R(G,p)=\sum_{k=1}^{n} S_k(G)p^kq^{n-k}.
```

Vertex connectivity $`\kappa`$ measures how many vertices must be removed to disconnect the graph or leave a single vertex. The two measures weight failures in different ways.

## Build it with ten edges

Take two groups, $`A,B,C`$ and $`1,2,3,4`$. Connect every letter to every number **except** $`A1`$ and $`B2`$. No two letters or two numbers are adjacent. The base $`X`$ has ten edges, minimum degree two and no cut vertex.

- **Restore $`A1`$** to obtain $`Y=K_{3,4}-B2`$. Removing $`A,C`$ isolates 2. Deleting any one vertex leaves a complete bipartite graph with at least two vertices on each side and at most one missing cross edge. This is connected, so $`\kappa(Y)=2`$. Restoring $`B2`$ gives the same result up to relabeling.
- **Connect 1 to 2** to obtain $`W`$. All five-vertex subsets are connected, so $`\kappa(W)=3`$. To see this, after two deletions at least one letter survives. If both 3 and 4 are gone, $`C`$ joins both special vertices and each other letter sees one of them. Otherwise, a surviving ordinary number connects all letters. A surviving special number that has lost both its letter neighbors can reach the remaining letter through the other special number. Deleting the three neighbors of 3 isolates it, so three deletions suffice.

Only the second move increases connectivity, since any other edge leaves 1 or 2 with degree two. It also **uniquely maximizes algebraic connectivity** and has the largest Fiedler distance in $`X`$. See the [exact spectral calculation](SPECTRAL.md).

| Graph | 1 survivor | 2 | 3 | 4 | 5 | 6 | 7 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Base $`X`$ | 7 | 10 | 20 | 25 | 19 | 7 | 1 | 89 |
| Restore $`A1`$, graph $`Y`$ | 7 | 11 | **25** | 30 | 20 | 7 | 1 | **101** |
| Join 1 to 2, graph $`W`$ | 7 | 11 | 22 | 30 | **21** | 7 | 1 | **99** |

For $`Y`$, the complete bipartite graph has $`7\cdot15=105`$ sets meeting both sides. Removing $`B2`$ spoils $`2^3+2^2-1=11`$ of them, those containing $`B,2`$ in which at least one endpoint is alone on its side. Including the seven singletons gives $`105-11+7=101`$.

An especially short way to check the difference is to list every pattern on which the two upgrades disagree. For example, $`A13`$ means precisely $`A,1,3`$ survive.

| Survivors | Connected only after restoring $`A1`$ | Connected only after joining 1 and 2 |
|---|---|---|
| 2 | $`A1`$ | $`12`$ |
| 3 | $`AB1,\ AC1,\ A13,\ A14`$ | $`B12`$ |
| 4 | $`ABC1,\ A134`$ | $`B123,\ B124`$ |
| 5 | — | $`B1234`$ |

The two moves tie on the remaining 116 outcomes. On balance, the restoration gains three triples in exchange for one five-set. At $`p=1/2`$ this is a gain of $`2/128=1/64`$, or **1.5625 percentage points**. With at most two failures the five-set matters, but when more vertices fail the triples matter too.

## Why no other network can beat both

Consider an arbitrary graph $`G`$ with seven vertices and eleven edges. We will bound each $`S_k`$ by the corresponding entry in either the $`Y`$ row or the $`W`$ row. The entries for $`k=1,2`$ are forced and those for $`k=6,7`$ cannot be improved. Only $`k=3,4,5`$ require work.

**Triples.** Let $`T`$ count triples with an odd number of edges. Counting incidences of edges with triples gives $`2S_3=55-T`$. An odd triple exists since 55 is odd. Every four-set has an even number of odd triples, as each edge occurs twice. Fix one odd triple. Thus each of the four outside vertices gives a further odd triple, so $`T\ge5`$ and $`S_3\le25`$.

**If a vertex has degree at most two**, it has at least four nonneighbors. Together with four of them it gives a disconnected five-set, so $`S_5\le20`$. For $`S_4`$, degree at most one already gives at least ten disconnected four-sets. Suppose then that $`v`$ has degree two. There are four disconnected four-sets consisting of $`v`$ and three of its four nonneighbors. We need just one more.

Look at the complement $`H=\overline G`$ with $`v`$ removed. It has six vertices and six edges. If any vertex there has degree at least three, it and three neighbors give the extra failure avoiding $`v`$. Otherwise this graph is 2-regular, a union of cycles. Some edge must cross between the four neighbors of $`v`$ in $`H`$ and the other two vertices, as two vertices cannot be a union of cycles in a simple graph. Take its endpoint in the group of four and all three of that endpoint's neighbors in $`H`$, including $`v`$. The endpoint is isolated in $`G`$, and $`v`$ is not isolated, so we have a fifth distinct failure. Hence $`S_4\le35-5=30`$. This proves all the bounds in the $`Y`$ row.

**If all degrees are at least three**, the degree sequence is $`4,3,3,3,3,3,3`$. Some triangle exists. Otherwise the four neighbors of the degree-four vertex are independent, and each needs an edge to both remaining vertices. Those eight incidences exceed their total degree of six. Counting two-edge paths and correcting for triangles gives

```math
 S_3=\sum_i\binom{d_i}{2}-2\,\#\{\text{triangles}\}\le 24-2=22.
```

The bound $`S_5\le21`$ is immediate.

For $`S_4`$, each degree-three vertex gives a disconnected four-set consisting of itself and all its nonneighbors. Five distinct such sets suffice. If two coincide, their defining vertices $`u,v`$ are nonadjacent and share the same three neighbors $`P`$. Call the remaining two vertices $`a,b`$. Removing $`u,v`$ leaves five edges. Both $`a,b`$ still have degree at least three, so they must be adjacent and all five edges must touch at least one of them. Each sends two edges to $`P`$, and these two pairs cover $`P`$ because every vertex in $`P`$ needs degree at least three in $`G`$. The result is precisely $`W`$, with $`P`$ as the letter side and $`a,b`$ as the special numbers. It has five disconnected four-sets, namely $`1234,A134,B234,ABC1,ABC2`$. This proves the bounds in the $`W`$ row.

All entries are attainable simultaneously within each row. This proves global optimality at one half without any search or assumption about an outside graph database.

## An exact switch

Subtracting the two rows yields

```math
 R(Y,p)-R(W,p)=p^3(1-p)^2\big[3(1-p)^2-p^2\big].
```

The positive interior root is $`p_*=\sqrt3/(1+\sqrt3)=(3-\sqrt3)/2\approx0.6339745962`$.

For every $`0<p<p_*`$, $`Y`$ is globally optimal. For $`p_*<p<1`$, $`W`$ is globally optimal. Both are optimal at $`p_*`$. In particular the lower-connectivity choice wins over a whole interval of probabilities.

There are ties between nonisomorphic graphs on the lower interval. By the [parity lemma](PARITY.md), every graph attaining $`S_3=25`$ is obtained by toggling one pair of a complete bipartite graph with ten or twelve edges. The possibilities are $`Y`$, or $`K_{2,5}`$ with one edge added inside either side. All three have the same profile, as a single internal edge in a complete bipartite graph changes only the pair count. On the upper interval $`W`$ is unique up to isomorphism. Indeed, equality $`S_3=22`$ in the high-degree case forces exactly one triangle. There must be exactly one edge within the four neighbors of the degree-four vertex. The remaining two vertices each have three edges into that neighborhood. They must attach to different endpoints of its sole edge to avoid a second triangle. This reconstructs $`W`$.

## Smallest example and further checks

- [A proof of minimality](MINIMALITY.md) rules out every smaller order and every smaller starting edge count for an interior probability under the no-pendant assumption.
- [The independent finite checks](verify.py) cover all possible starting graphs through seven vertices and all their missing edges. The [machine-readable certificate](seven.json) includes all eleven possible insertions into $`X`$.
- [Lean proof](../../lean/Discoveries/Seven.lean) of the counterexample at one half and the two profile bounds.
- [Sources and scope](SOURCES.md) for the precise assertion and earlier work.
