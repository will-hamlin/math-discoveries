# A prescribed induced union of cliques in a regular graph

[Overview](README.md) · [Complete proof as a PDF](note.pdf) · [Lean theorem](../../formal/Zykov/Question.lean) · [Flow lemma](FLOW.md) · [Dense endpoint](DENSE.md) · [Sources](SOURCES.md)

Let $`Z(s,a)`$ denote the disjoint union of $`a`$ cliques whose sizes differ by at most one and sum to $`s`$. Put

```math
s=\min\{\lfloor n/2\rfloor,n-d\}, \qquad y=n-s .
```

Take $`s=0`$ when $`n=0`$. For a simple graph $`G`$, write $`\alpha(G)`$ for the largest size of an independent set. We call $`(n,d,a)`$ **feasible** if some simple $`d`$-regular graph on $`n`$ vertices has $`\alpha(G)\le a`$.

**Theorem.** Let $`1\le d<n`$ and $`1\le a\le s`$ be integers. Every feasible triple admits a realization inducing $`Z(s,a)`$. In particular the realization has $`\alpha(G)=a`$. This answers [Galvin and Marmorino, Question 6.3](https://arxiv.org/pdf/2410.19959v1#page=28) affirmatively.

More precisely, feasibility is equivalent to $`nd`$ even, $`n\le a(d+1)`$, and the following two conditions whenever they apply.

| Case | Additional requirement |
| :--- | :--- |
| $`a=2`$ and $`n`$ odd | $`5(n-d-1)\le 2n`$ |
| $`a\ge3`$ and $`n=a(d+1)-1`$ | $`d=2`$ |

The normalization $`a\le s`$ is harmless. An independent set in a positive-degree regular graph has at most half the vertices, by counting its incident edges. All $`d`$ neighbors of any member are outside the set, giving the second bound $`n-d`$. If empty parts are allowed, any larger input bound can be replaced by $`s`$.

The [mathlib statement](../../formal/Zykov/Question.lean) uses the complement of the Turán graph to include empty parts. It also covers $`d=0`$ and $`s=0`$. For degree zero any $`s`$ vertices form an independent set, and feasibility forces $`a\ge n`$. For $`s=0`$ take the empty set.

## 1. Necessary conditions

Evenness follows by summing degrees. The closed neighborhoods of the members of any maximal independent set cover the graph, so $`n\le a(d+1)`$.

**Odd order and two parts.** For $`a=2`$ the complement is triangle-free and $`r`$-regular, with $`r=n-d-1\ge1`$. We show $`5r\le2n`$.

Suppose $`5r>2n`$. Two vertices with a common neighbor have more than $`r/2`$ common neighbors. Indeed their neighborhoods both avoid the neighborhood of that common neighbor, so the union has size at most $`n-r`$. The intersection then has size at least $`3r-n>r/2`$.

Fix a vertex $`x`$. Color a vertex red if its neighborhood meets $`N(x)`$, blue otherwise. Two red vertices see more than half of $`N(x)`$ each, so they have a common neighbor and cannot be adjacent. Two adjacent blue vertices would have disjoint neighborhoods, both disjoint from $`N(x)`$, forcing $`3r\le n`$. Thus every edge crosses the color classes. Counting edges from either side shows that the classes have equal size. This contradicts odd order.

**One vertex short.** Suppose $`a\ge3`$ and $`n=a(d+1)-1`$. Take a maximum independent set. The covering bound forces its size to be $`a`$. Its closed neighborhoods cover every vertex exactly once except for one vertex covered twice.

For each of the $`a-2`$ centers outside that overlap, its closed neighborhood is a clique. Two nonadjacent vertices there could otherwise replace the center and enlarge the independent set, since neither sees any other center. The clique has size $`d+1`$, so regularity makes it a whole component. Removing those components leaves a $`d`$-regular graph on $`2d+1`$ vertices with independence number at most two. Its complement is also $`d`$-regular. The triangle-free degree bound gives $`5d\le 2(2d+1)`$, hence $`d\le2`$. Parity excludes $`d=1`$.

## 2. Constructions for one or two parts and the exceptional case

For $`a=1`$ we must have $`d=n-1`$. Use the complete graph.

For $`a=2`$ we construct the **complement** $`H`$ of the desired graph. It must be triangle-free, $`r=n-d-1`$ regular, and contain an induced complete bipartite graph with balanced parts on $`s`$ vertices.

**Even order.** Write $`n=2h`$, $`p=\lfloor s/2\rfloor`$ and $`q=s-p`$. Then $`s-1\le r\le h`$. Use a bipartite complement with $`h`$ vertices on each side, and split off blocks of sizes $`p`$ and $`q`$ on the left and right. Prescribe the four edge counts below.

| Left / right | Selected $`q`$ | Other $`h-q`$ |
| :--- | ---: | ---: |
| Selected $`p`$ | $`pq`$ | $`p(r-q)`$ |
| Other $`h-p`$ | $`q(r-p)`$ | $`r(h-s)+pq`$ |

All counts are nonnegative. The unused capacity in the last block pair is $`(h-r)(h-s)`$, and the other bounds follow from $`r\le h`$. Each row or column total is $`r`$ times its block size. The [distribution lemma](FLOW.md#distributing-counts) makes the degrees exactly $`r`$ while keeping the selected rectangle complete.

**Odd order.** Write $`r=2k`$, where $`k\ge1`$ by parity and normalization, and $`n=5k+2u+\varepsilon`$ with $`u\ge0`$ and $`\varepsilon\in\{0,1\}`$. The triangle-free degree bound makes this possible. Use five independent blocks in cyclic order. The last block is nonempty since $`\varepsilon=1`$ implies $`k`$ is even.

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

Here $`y-s`$ is zero or one. Put $`k=\lceil n/a\rceil`$ and $`t=ak-n`$. There are $`t`$ short columns of size $`k-1`$ and the other columns have size $`k`$. Each column splits as equally as possible between its two cells. Indeed both rows use only $`u=\lfloor s/a\rfloor`$ and $`u+1`$.

Set $`d_0=k-1`$ unless $`t=1`$, in which case set $`d_0=k`$. In the second case $`d=k-1`$ would give the excluded one-vertex-short parameters, so always $`d_0\le d`$. Write $`r_i=d_0+1-z_i`$ for each residual degree. The demands are $`x_i r_i`$ and $`y_i r_i`$. Every column has residual degree at most one, with the possible exception of a single short column of residual degree two.

**A weighted matching test.** Let $`P,Q`$ be the total demands of the first and second rows respectively. We claim that it suffices to prove

```math
z_i r_i \le P \le Q \qquad\text{for every }i.
```

Each allowed pair has capacity at least the smaller of its two demands, since at least one of its columns has residual degree at most one. In the bipartite double cover, replace each cell by one copy per unit of demand on each side and connect all copies of allowed pairs. A perfect matching gives a directed allocation within the original capacities, which can be averaged with its transpose. By Hall’s theorem it suffices to check $`b(S)\le b(N(S))`$ for sets of cells. Indeed a subset of copies has the same neighbors as all copies of its represented cells.

It is enough to test independent sets of cells. In any set $`S`$, put $`R=S\setminus N(S)`$. This is independent. The neighbors of $`R`$ lie outside $`S`$, while $`S\setminus R`$ already lies in $`N(S)`$. Thus the inequality for $`R`$ gives the one for $`S`$.

- Two or more first-row cells see the entire second row, which supplies at least $`P`$.
- A single first-row cell $`X_i`$ sees every second-row cell except $`Y_i`$. Its demand fits since $`x_i r_i+y_i r_i\le Q`$.
- An independent set containing $`Y_i`$ lies in column $`i`$, and its neighbors include every other column. Its demand is at most $`P`$ and the others supply at least $`P+Q-P=Q`$.

**Checking the totals.** Write $`A,B`$ for the numbers of first- and second-row vertices in short columns. Then $`0\le B-A\le1`$. If short columns have even size they split equally. Otherwise all long columns split equally, so $`B-A=y-s`$.

When $`t\ne1`$, we have $`P=A,\ Q=B`$. For $`t=0`$ all demands vanish. For $`t\ge2`$, the sum $`A+B=t(k-1)`$ implies $`P\ge k-1`$, the largest column demand.

When $`t=1`$, we have $`P=s+A,\ Q=y+B`$. Here $`2s\ge n-1=ak-2\ge3k-2`$ and $`2A\ge k-2`$. Hence $`P\ge2(k-1)`$, which covers both the short column demand $`2(k-1)`$ and each long column demand $`k`$.

This proves the low endpoint. The [formal construction](../../formal/Zykov/Columns.lean) combines it with the [dense endpoint](DENSE.md) and the [rounding argument](FLOW.md).

## Consequence for counting

The independent sets wholly inside the first row already give the lower bound

```math
\max_G i(G)\ \ge\ \prod_{i=1}^a(1+x_i),
```

where $`G`$ ranges over the feasible graphs and $`i(G)`$ includes the empty set. We also obtain this bound in the exceptional constructions by using the part sizes of the induced copy. Deleting a vertex from a largest part repeatedly gives balanced witnesses at all smaller orders down to $`a`$. Determining the maximum itself is a separate question.
