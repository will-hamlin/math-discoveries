# Counting connected triples

This lemma is used in the [proof](PROOF.md) and [minimality argument](MINIMALITY.md). Let $`S_3(G)`$ count the triples inducing a connected subgraph.

For a simple graph $`G`$ with $`n\ge5`$ vertices and $`e`$ edges, let $`T`$ count unordered triples inducing an odd number of edges. Each edge belongs to $`n-2`$ triples. A triple with zero, one, two or three edges contributes respectively zero, one, zero or one to $`T`$. It contributes to $`S_3`$ precisely in the last two cases. Therefore

```math
                    2S_3(G)=e(n-2)-T.
```

Every four vertices contain an even number of odd triples, since each of the six potential edges occurs twice. If $`T=0`$, fix a vertex and partition the graph into its neighbors and the remaining vertices. Evenness on triples containing that vertex forces all cross edges and no internal edges. Thus the graph is complete bipartite, allowing an empty part.

If $`T>0`$, take an odd triple $`A`$. For each vertex outside $`A`$ there is at least one further odd triple in the four vertices obtained by adjoining it. All those triples are distinct, so $`T\ge n-2`$.

In the equality case, each outside vertex $`w`$ determines a unique pair in $`A`$ that forms an odd triple with $`w`$. All such pairs coincide. Indeed, if two vertices gave different pairs, take the first pair and those two vertices. Only one of the four triples would be odd, since no further odd triples are available. This is impossible. So the odd triples are exactly those containing one fixed pair. Toggle that pair and they all become even. Conversely, toggling any one pair of a complete bipartite graph produces exactly $`n-2`$ odd triples.
