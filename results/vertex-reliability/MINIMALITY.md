# Why seven vertices and ten starting edges are minimal

The [example](PROOF.md) minimizes both the number of vertices and the initial number of edges for a counterexample to the necessity assertion, for **interior** survival probabilities and a connected simple starting graph without pendant vertices. The comparison after insertion is with all connected simple graphs of the resulting order and size, as in the cited definition. At the endpoints the problem degenerates because every graph ties.

Write $`G`$ for a proposed globally optimal result of one insertion, with $`n`$ vertices and $`m`$ edges. It has minimum degree at least two. The following elementary argument is useful in its own right.

## Concentrating branches

**Claim.** A connected graph of minimum degree at least two with a cut vertex cannot be globally best at any $`0<p<1`$.

Let $`r`$ be a cut vertex and choose two components $`A,B`$ of $`G-r`$. Each has at least two vertices by the degree assumption. Choose $`a\in A,\ b\in B`$ adjacent to $`r`$. Identify $`a,b`$ as a single vertex $`w`$, retaining one copy of the edge to $`r`$. Add a fresh leaf at $`r`$. This preserves order and size because the only common neighbor of $`a,b`$ was $`r`$. The new graph is simple and connected. The no-pendant assumption is on the starting graph. The global comparison class permits the new leaf.

Count connected sets by the generating polynomial in $`t=p/(1-p)>0`$, with weight $`t^{|S|}`$. The common factor $`(1-p)^n`$ converts this count to reliability.

*Sets avoiding $`r`$.* All old sets still occur after renaming $`a`$ or $`b`$ as $`w`$. The only collision is the pair of singleton sets, replaced by the singletons at $`w`$ and at the new leaf. There is at least one additional connected set consisting of $`w`$ with a neighbor from each old component. These neighbors exist by minimum degree.

*Sets containing $`r`$.* In $`A`$ write $`U`$ for the generating polynomial of choices omitting $`a`$ that are connected when $`r`$ is included. Allow the empty choice. Write $`V`$ for the corresponding choices including $`a`$, with its own weight factored out. Then $`V\ge U`$ coefficientwise, since adding $`a`$ to a valid choice preserves connectivity via $`r`$. Use $`U',V'`$ for $`B`$. The factors for these two branches change by

```math
 (1+t)(UU'+tVV')-(U+tV)(U'+tV')=t(V-U)(V'-U')\ge0.
```

When $`w`$ is selected, both it and $`r`$ are joined, so each old component can be tested separately. The factor $`1+t`$ is the new leaf. Choices in all other branches and the weight of $`r`$ are unchanged.

Thus the new graph is strictly better for every interior probability, proving the claim.

## The lower bounds

By the claim, $`\kappa(G)\ge2`$. If another insertion raises connectivity strictly higher, that graph must have minimum degree at least three. Consequently $`2m\ge3n`$.

For $`n\le5`$, this forces the missing edges in a suitable graph of that order and size to fit in a matching. Indeed, there are at most two missing edges when $`n=5`$, none when $`n=4`$, and the degree condition is impossible below four. A complete graph minus a matching connects every set of size at least three. It therefore maximizes every coefficient $`S_k`$. Any optimizer at an interior probability must attain all those maxima, so none can have smaller connectivity.

For $`n=6`$, $`m\ge9`$. In each case we can again maximize every coefficient simultaneously.

| $`m`$ | A maximizing graph | $`S_3`$ |
|---:|---|---:|
| 9 | $`K_{3,3}`$ | 18 |
| 10 | $`K_{3,3}`$ with one internal edge | 18 |
| 11 | $`K_{3,3}`$ with two edges inside the same part | 19 |
| 12 to 15 | $`K_6`$ with a matching of $`15-m`$ edges removed | 20 |

Every graph displayed connects all sets of size at least four. For nine edges $`2S_3=4m-T\le36`$ by [triple parity](PARITY.md). For ten edges $`T>0`$, since a complete bipartite graph on six vertices has at most nine edges. Thus $`T\ge4`$ and $`S_3\le18`$. For eleven edges there are four missing pairs. Two share an endpoint, giving a disconnected triple, so $`S_3\le19`$. The last row is immediate.

In all cases every coefficient of the objective has a positive weight for $`0<p<1`$. An optimizer must therefore attain all simultaneous maxima. Its vertex connectivity is then maximal too, because connectivity is determined by the largest size at which a disconnected subset exists, with the complete graph handled separately.

Hence $`n\ge7`$, which forces $`m\ge\lceil3n/2\rceil\ge11`$. The starting graph must have at least **ten edges**, and the example meets both bounds. $`\square`$

## If pendant vertices are allowed

The path $`1,2,3,4,5`$ is a smaller illustration. Adding $`14`$ creates a four-cycle with a leaf, and adding $`15`$ creates a five-cycle. Their profiles are respectively $`(5,5,6,4,1)`$ and $`(5,5,5,5,1)`$. The first wins by $`p^3(1-p)(1-2p)`$ for $`p<1/2`$. The maximum possible $`S_3`$ is six by the parity lemma at five vertices and five edges. Only the five-cycle connects all four-sets, since this forces minimum degree two. This proves the two rows cover all competitors. The path has leaves, so it does not meet the restriction used above.
