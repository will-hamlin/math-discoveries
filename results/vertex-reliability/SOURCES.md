# Statement and prior work

[Result](README.md) · [Proof](PROOF.md) · [Formal verification](../../lean/Discoveries/Seven.lean)

The target is a necessary condition proposed to motivate the algebraic connectivity heuristic in Carla Silva Oliveira, Fausto Pinheiro Junior and José André de Moura Brito, [*Spectral heuristics applied to vertex reliability*](https://link.springer.com/article/10.1007/s12597-026-01151-9), *OPSEARCH* (2026), §§2.2 and 3.1.1. The [2022 preprint](https://arxiv.org/pdf/2211.08514v1#page=3) gives the assertion on page 3, §IV-A.1, and the definitions on page 2.

## Two comparison classes

Let $`X`$ be a connected simple graph of minimum degree at least two with $`n`$ vertices and $`m`$ edges. Let $`\mathcal Y`$ be the graphs obtained by inserting one missing edge into $`X`$. Let $`\Omega(n,m+1)`$ be **all** connected simple graphs of that final order and size. For $`Y\in\mathcal Y`$ the implication in question is

```math
\left(\exists p\in[0,1]\ \forall H\in\Omega(n,m+1),\quad R(Y,p)\ge R(H,p)\right)
\ \Longrightarrow\
\left(\forall W\in\mathcal Y,\quad \kappa(Y)\ge \kappa(W)\right).
```

Here $`R`$ is the probability that the surviving induced graph is nonempty and connected, with independent vertex survival probability $`p`$. The paper calls the premise *locally best*, referring to the choice of probability. The comparison still runs over the entire class of graphs. Our witness uses $`p=1/2`$, so it also addresses the version with strict interior probabilities.

Because the one-edge additions form a subset of the larger class, a global reliability maximizer also maximizes reliability among the additions at that probability. The inference about vertex cuts needs a separate argument. All three graphs in the example have minimum degree at least two. The paper’s empirical comparisons of heuristics are separate from the implication.

## Earlier work and scope

- Goldschmidt, Jaillet and LaSota, [*On Reliability of Graphs with Node Failures*](https://web.mit.edu/~jaillet/www/general/networks-pj-94.pdf#page=7), *Networks* 24 (1994), §4.3, already distinguished reliability maximizers from graphs of maximum connectivity. Their star with an extra edge has leaves. Here both competing insertions must start from the **same** graph without leaves.
- Section 3 of the [OPSEARCH paper](https://doi.org/10.1007/s12597-026-01151-9) reports that Pinheiro Junior’s 2022 undergraduate thesis evaluated one-edge additions on graphs of orders 4 through 9. That range includes the example here. The [public code](https://github.com/fausto-mpj/monografia_grafos/blob/master/20220128-Monografia.jl#L767-L790) compares insertions using integrated reliability. We could not retrieve the full thesis or determine whether it identified this contradiction.

As of 28 December 2026, our search found no earlier explicit refutation of this implication. We make no claim of priority. Will Hamlin used OpenAI Codex for the search, proofs, formalization and checks. The result has had no external review.
