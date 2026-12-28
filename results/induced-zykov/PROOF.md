# A prescribed induced union of cliques in a regular graph

[Overview](README.md) · [Flow lemma](FLOW.md) · [Dense endpoint](DENSE.md) · [Sources](SOURCES.md)

Let $`Z(s,a)`$ denote the disjoint union of $`a`$ cliques whose sizes differ by at most one and sum to $`s`$. Put

```math
s=\min\{\lfloor n/2\rfloor,n-d\}, \qquad y=n-s .
```

For a simple graph $`G`$, write $`\alpha(G)`$ for the largest size of an independent set. We call $`(n,d,a)`$ **feasible** if some simple $`d`$-regular graph on $`n`$ vertices has $`\alpha(G)\le a`$.

**Theorem.** Let $`1\le d<n`$ and $`1\le a\le s`$ be integers. Every feasible triple admits a realization inducing $`Z(s,a)`$. In particular the realization has $`\alpha(G)=a`$. This answers [Galvin and Marmorino, Question 6.3](https://arxiv.org/pdf/2410.19959v1#page=28) affirmatively.

More precisely, feasibility is equivalent to $`nd`$ even, $`n\le a(d+1)`$, and the following two conditions whenever they apply.

| Case | Additional requirement |
| :--- | :--- |
| $`a=2`$ and $`n`$ odd | $`5(n-d-1)\le 2n`$ |
| $`a\ge3`$ and $`n=a(d+1)-1`$ | $`d=2`$ |

The normalization $`a\le s`$ is harmless. An independent set in a positive-degree regular graph has at most half the vertices, by counting its incident edges. All $`d`$ neighbors of any member are outside the set, giving the second bound $`n-d`$. If empty parts are allowed, any larger input bound can be replaced by $`s`$.

## 1. Necessary conditions

Evenness follows by summing degrees. The closed neighborhoods of the members of any maximal independent set cover the graph, so $`n\le a(d+1)`$.

**Odd order and two parts.** For $`a=2`$ the complement is triangle-free and $`r`$-regular with $`r=n-d-1\ge1`$. A positive-degree regular bipartite graph has equal part sizes. At odd order there is therefore a shortest odd cycle of length $`g\ge5`$. This cycle has no chord, since a chord creates a shorter odd cycle. Every outside vertex has at most two neighbors on the cycle. Otherwise the cyclic gaps between its neighbors are all at least two and at least one gap is odd. This odd gap has length at most $`g-4`$, so closing it through the outside vertex gives a shorter odd cycle. Counting neighbors on the cycle over all vertices yields $`5r\le gr\le2n`$.

**One vertex short.** Suppose $`a\ge3`$ and $`n=a(d+1)-1`$. Take a maximum independent set. The covering bound forces its size to be $`a`$. Its closed neighborhoods cover every vertex exactly once except for one vertex covered twice.

For each of the $`a-2`$ centers outside that overlap, its closed neighborhood is a clique. Two nonadjacent vertices there could otherwise replace the center and enlarge the independent set, since neither sees any other center. The clique has size $`d+1`$, so regularity makes it a whole component. Removing those components leaves a $`d`$-regular graph on $`2d+1`$ vertices with independence number at most two. Its complement is also $`d`$-regular. The odd-cycle bound gives $`5d\le 2(2d+1)`$, hence $`d\le2`$. Parity excludes $`d=1`$.

## 2. Constructions for one or two parts and the exceptional case

For $`a=1`$ we must have $`d=n-1`$. Use the complete graph.

For $`a=2`$ we construct the **complement** $`H`$ of the desired graph. It must be triangle-free, $`r=n-d-1`$ regular, and contain an induced complete bipartite graph with balanced parts on $`s`$ vertices.

**Even order.** Write $`n=2h`$. We have $`s-1\le r\le h`$. Use two copies of the integers modulo $`h`$. Join left $`i`$ to right $`i,i+1,\ldots,i+r-1`$. Put $`b=\lfloor s/2\rfloor`$. Left indices $`0,\ldots,b-1`$ and right indices $`b-1,\ldots,s-2`$ give the required subgraph, since every right-minus-left difference lies between zero and $`s-2`$.

**Odd order.** Write $`r=2k`$, where $`k\ge1`$ by parity and normalization, and $`n=5k+2u+\varepsilon`$ with $`u\ge0`$ and $`\varepsilon\in\{0,1\}`$. The odd-cycle bound makes this possible. Use five independent blocks in cyclic order. The last block is nonempty since $`\varepsilon=1`$ implies $`k`$ is even.

| Block | Size | Edges to the next block |
| :--- | ---: | ---: |
| $`A`$ | $`k`$ | $`k(k+\varepsilon)`$ |
| $`B`$ | $`k+\varepsilon`$ | $`k(k+\varepsilon)`$ |
| $`C`$ | $`k+u+\varepsilon`$ | $`k(k+2u+\varepsilon)`$ |
| $`D`$ | $`k+u`$ | $`k(k-\varepsilon)`$ |
| $`E`$ | $`k-\varepsilon`$ | $`k(k-\varepsilon)`$ |

Use only consecutive block pairs. The counts fit their capacities. In particular the unused capacity on $`CD`$ is $`u(u+\varepsilon)`$. Each block has exactly $`2k`$ incident edges per vertex on average, so the [distribution lemma](FLOW.md#distributing-counts) realizes these numbers with all degrees $`2k`$. No triangle can occur. Both pairs incident to $`A`$ are complete, giving an induced $`K_{k,2k}`$. As $`s\le2k+1`$, we can select the two desired part sizes within it.

**The exception $`a\ge3,\ d=2,\ n=3a-1`$.** Use a five-cycle and $`a-2`$ disjoint triangles in $`G`$. Its independence number is $`a`$. Select two nonadjacent cycle vertices and one vertex per triangle. Select a second vertex from each of $`s-a=\lfloor(a-1)/2\rfloor\le a-2`$ triangles. This induces precisely $`Z(s,a)`$.

## 3. Reserve the induced subgraph

Assume $`a\ge3`$ and exclude the exceptional case above. Partition the vertices into two rows of cells, $`X_i`$ and $`Y_i`$ for $`1\le i\le a`$. The sizes $`x_i`$ are balanced with sum $`s`$ and sorted in increasing order. The sizes $`y_i`$ are balanced with sum $`y`$ and sorted in decreasing order. Hence the column sizes $`z_i=x_i+y_i`$ are balanced too. Indeed the larger entries of one row occupy a suffix and those of the other a prefix, so either these sets are disjoint or their union covers all indices.

Make each column $`X_i\cup Y_i`$ a clique. Add edges only between **different columns**, and **never between two first-row cells**. Each vertex in column $`i`$ needs residual degree $`d+1-z_i`$. This degree is nonnegative since $`n\le a(d+1)`$. The first row will always induce the desired graph. The full column cliques give $`\alpha(G)\le a`$.

It is enough to construct **fractional** edges under these restrictions, with weights in $`[0,1]`$ and the required degree at each vertex. Indeed, aggregate the edge weights between cells. The demand of each cell is integral and the sum of these demands is

```math
nd-\sum_i z_i(z_i-1),
```

which is even. The [flow and rounding lemma](FLOW.md) makes the cell totals integral and distributes them to actual vertices. We use fractional edges only to prove existence. The [generator](construct.py) computes integral totals at the requested degree directly.

At degree $`y`$, the [dense endpoint lemma](DENSE.md) supplies the fractional graph on these very cells. If $`d=y`$ we are done. Otherwise $`d<y`$ forces $`s=\lfloor n/2\rfloor`$, so the row sizes differ by at most one. We next realize a low degree $`d_0\le d`$ on the same cells. Taking weight $`(d-d_0)/(y-d_0)`$ on the dense graph and the remaining weight on the low graph realizes $`d`$. All prescribed adjacencies and nonadjacencies are preserved.

## 4. The low endpoint

Put $`k=\lceil n/a\rceil`$ and $`t=ak-n`$. There are $`t`$ columns of size $`k-1`$ and $`a-t`$ of size $`k`$. Each column splits as equally as possible between its rows. To see this, write $`s=au+b`$ with $`0\le b<a`$. Every cell in either row has size $`u`$ or $`u+1`$, since $`y=s`$ or $`s+1`$. Among the odd columns, the extra vertices are split evenly between rows, with a possible surplus of one in the second row.

We use a simple fractional matching on the **extra vertices** of any family of $`m\ge2`$ odd columns accounting for all the odd columns. Let $`p`$ extras be in the first row and $`q`$ in the second. Then $`q=p`$ or $`q=p+1`$. Give each first-to-second pair weight $`1/q`$. These extras are in different columns. If $`q=p+1`$, give each pair of second-row extras weight $`1/(q(q-1))`$, valid since $`q\ge2`$. Every extra receives degree one.

### No short column or at least two

When $`t\ne1`$, take $`d_0=k-1\le d`$. Only the short columns need additional degree, one per vertex. If $`t=0`$ there is nothing to do. Otherwise take $`\lfloor(k-1)/2\rfloor`$ vertices in each cell of every short column as its core. In a cyclic ordering of the short columns, match each first-row core bijectively to the next second-row core. If the short size is odd, all long columns are even, so the extra-vertex rule completes the construction.

### Exactly one short column

When $`t=1`$, the one-vertex-short obstruction and the exclusion of its exceptional case imply $`d\ge k`$. Take $`d_0=k`$. The short column has $`h=k-1`$ vertices needing degree two. Each of the $`b=a-1\ge2`$ long columns has $`k`$ vertices needing degree one.

Select a core of $`L=\lfloor k/2\rfloor`$ vertices in each long cell. Denote the short cell sizes by $`x_0,y_0`$. We have $`2x_0\le h`$, since if the short column is odd it is the only odd one. Distribute the following total weights uniformly over all pairs of vertices of the indicated sets.

| From the short column | To the long columns | Total weight |
| :--- | :--- | ---: |
| First row | Second-row cores | $`2x_0`$ |
| Second row | First-row cores | $`h`$ |
| Second row | Second-row cores | $`h-2x_0`$ |

Both short cells receive degree two per vertex, and each long core vertex receives $`h/(bL)\le1`$, which also bounds each edge weight. Add the remaining degree $`1-h/(bL)`$ on a cyclic matching of long cores as before. If $`k`$ is odd, the extra vertices of the long columns are exactly all extras, and the same fractional matching applies. This finishes the low endpoint and the proof.

## Consequence for counting

The independent sets wholly inside the first row already give the lower bound

```math
\max_G i(G)\ \ge\ \prod_{i=1}^a(1+x_i),
```

where $`G`$ ranges over the feasible graphs and $`i(G)`$ includes the empty set. We also obtain this bound in the exceptional constructions by using the part sizes of the induced copy. Deleting a vertex from a largest part repeatedly gives balanced witnesses at all smaller orders down to $`a`$. Determining the maximum itself is a separate question.
