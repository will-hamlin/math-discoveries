# Sources and scope

* N. Alberti, L. Cao, N. Gavranović, A. Gebre, S. J. Miller, M. Palomares, D. Pradhan and E. Upton, [The Longest Game in the Zeckendorf Game, §3](https://arxiv.org/pdf/2612.21935v1#page=16). The final question asks about combining-vector uniqueness and the lazy two-phase structure in the multi-branch setting. We give both the aggregate and the branch-resolved answers.
* N. Alberti, L. Cao, K. Daniewski, N. Gavranović, A. Gebre, S. J. Miller, M. Palomares, D. Pradhan and E. Upton, [Variants of the Zeckendorf Game, Definition 1.12](https://arxiv.org/pdf/2612.21319v1#page=5) and [§4.2](https://arxiv.org/pdf/2612.21319v1#page=16). The box for units is shared. The other boxes have distinct branch labels. The authors study terminal decompositions, invariants and length bounds. Their aggregate counts sum over labels.
* The proof uses [the ordinary move exchanges](../zeckendorf/PROOF.md), specialized to the Fibonacci case. The accompanying Lean files use $m+1$ branches indexed by $0,\ldots,m$. This covers every positive number of branches, with one shared root. The variable $m$ in the prose is the number of branches.

An optimal labeled play need not be unique. The criterion here concerns the multiset of its moves and the existence of a reordering that keeps labels. It does not require every play in its original order to visit the lazy board. No assertion about the winner under adversarial play is involved.

A search on 31 December 2026 Mountain time by arXiv number, paper title, m-branch Zeckendorf game, lazy phase, longest play and combining vector found no earlier resolution of this question. It does not establish priority. OpenAI Codex assisted with research, proofs, formalization, testing and exposition. There has been no independent human review.
