# From fractional edges to a simple graph

[Main proof](PROOF.md) · [Dense endpoint](DENSE.md) · [Implementation](factor.py) · [Lean proofs](../../formal/)

Treat a cell as one vertex of a smaller graph. An allowed pair of cells of sizes $`p,q`$ has capacity $`pq`$. All other pairs, including loops, have capacity zero. The demand of a cell is its size times the desired additional degree per vertex.

The host in the main proof has cells $`X_1,\ldots,X_a,Y_1,\ldots,Y_a`$. Its edges are $`X_iY_j`$ and $`Y_iY_j`$ for distinct indices. Every cell has positive size, every edge meets the second row, and the second row is complete.

## Fractional criterion

Write $`c_{uv}=c_{vu}`$ for nonnegative integer capacities, $`b_v`$ for nonnegative integer demands, $`c(v,S)=\sum_{u\in S}c_{vu}`$, and $`b(S)=\sum_{v\in S}b_v`$. Fractional edge weights meeting all demands and capacities exist exactly when every set $`S`$ of cells satisfies

```math
b(S)\le
\sum_{v\in S}c(v,S)+
\sum_{v\notin S}\min\{b_v,c(v,S)\}. \tag{1}
```

The first sum counts internal capacities twice. Necessity follows by counting the contributions to $`S`$.

For sufficiency, use the [bipartite double cover](https://personal.math.ubc.ca/~anstee/math523/523fractionalmatching.pdf). Make a left and a right copy of each cell. Give source-to-left and right-to-sink arcs capacity $`b_v`$. From left $`u`$ to right $`v`$ use capacity $`c_{uv}`$. For a cut with left set $`S`$ and right set $`T`$ on the source side, the required cut bound is

```math
b(S)-b(T)\le c(S,V\setminus T),
\qquad c(U,W)=\sum_{u\in U}c(u,W).
```

It suffices to check disjoint $`S,T`$. Removing $`I=S\cap T`$ from both keeps the left side and can only decrease the right side. The new term $`c(S\setminus I,I)`$ is bounded by the term $`c(I,V\setminus T)`$ that was removed, by symmetry. For disjoint sets, minimizing $`b(T)+c(S,V\setminus T)`$ over $`T\subseteq V\setminus S`$ gives exactly the right side of (1).

By max-flow min-cut and integral capacities there is an integer flow saturating all demands. Average the two directed loads on each pair. The resulting undirected edge weights obey the capacities, give each cell the average of its two equal totals, and are multiples of one half.

## Rounding on the two rows

Assume $`\sum b_v`$ is even. Consider just the edges with a half-integer weight that is not integral. Every cell has even degree in this graph because its demand is integral. The number of these edges is even because twice the sum of all edge weights is even.

Take one Euler circuit in each nonempty component. For an even-length circuit, alternately add and subtract one half around it. This preserves every demand and respects capacities. Odd-length circuits occur in pairs. Each contains a second-row cell. Choose one such cell on each circuit in a pair, and start the two tours there.

The edge between the chosen cells has positive capacity and integral weight, since the cells are in different components of the half-integer edges. Increase its weight by one if it has room, and otherwise decrease it by one. On each odd circuit alternate half-unit changes, taking the first and last changes with sign opposite to the change on the joining edge. At the starting cell these two changes exactly cancel the joining change. All other changes cancel in pairs. No half-integer edge was at a capacity boundary. This proves the integral realization of the cell totals.

## Distributing counts

Suppose an integer edge count $`m_{ij}`$ is prescribed for each pair of distinct cells, within capacity, and the total incident to each cell is divisible by its size. We can realize the totals by simple edges so every vertex in a cell has the same degree.

Start with any $`m_{ij}`$ distinct pairs between the two cells. If two vertices $`u,v`$ of the same cell have degrees differing by at least two, with $`u`$ higher, some neighbor $`w`$ of $`u`$ misses $`v`$. Replace $`uw`$ by $`vw`$. This preserves each pair total and strictly decreases the sum of squared degrees. At termination all degrees in each cell differ by at most one. Divisibility makes them equal.

Equivalently, [the code](factor.py) keeps a cyclic pointer in each cell. For a pair of sizes $`p,q`$, the first side receives $`\lfloor m_{ij}/p\rfloor`$ incidences per vertex and one more on the next $`m_{ij}\bmod p`$ vertices. Fill each vertex’s incidences from consecutive positions on the second side, advancing its pointer after every incidence. No row exceeds $`q`$, so no pair repeats. Each cell advances by its total incidence count modulo its size. All complete turns distribute incidences equally, and every pointer returns to zero.

The same distribution claim for fractional totals follows simply by spreading each total uniformly over all pairs between the two cells.

## Machine verification

Lean checks the [one-set criterion](../../formal/Zykov/Cuts.lean), [integral factor theorem](../../formal/Zykov/Factor.lean) and [distribution lemma](../../formal/Zykov/Distribute.lean) for arbitrary finite types. The formal proof of rounding takes a half-integral solution with the fewest fractional edges. An even circuit would reduce that number. So would two circuits through one vertex. The remaining odd circuits are vertex-disjoint and the clique supplies their connecting edges. [Rounding.lean](../../formal/Zykov/Rounding.lean) gives this argument without assuming a particular circuit decomposition.
