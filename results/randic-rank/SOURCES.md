# Source and prior work

[Result](README.md) · [Proof](PROOF.md)

**The statements.** They appear in `index_conjectures.csv` in the [archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip) accompanying Tristan Cazenave, [*Lemmas and Conjectures in Spectral Graph Theory*](https://arxiv.org/abs/2611.03879v2). The file dated 15 December 2026 marks all four as *ouverte* (open). They are machine-generated statements and are not in the paper’s Table 1.

| Entry | Statement in the archive |
| ---: | :--- |
| 481680 | `Randić ≤ ((rank(A) ^ 2) + μ1)` |
| 477903 | `Randić ≤ ((2 ^ rank(A)) + μ1)` |
| 501180 | `Randić ≤ ((rank(A) + λ1) ^ sqrt(2))` |
| 2322190 | `Randić ≤ (diam * (rank(A) + λ1))` |

Here `λ1` is the largest adjacency eigenvalue and `μ1` the largest Laplacian eigenvalue.

## Related work

- The proof that $`R\le q\rho/2`$ passes through graph energy. [Arizmendi and Arizmendi](https://doi.org/10.1016/j.laa.2020.09.025) prove that twice the Randić index is at most the energy and find the equality cases.
- The [Randić Matching Conjecture project](https://github.com/deepujain/randic-matching-conjecture) bounds the rank from above by a power of $`R`$. That is the opposite direction.

## Search on 28 December 2026

No earlier answer to these four entries was found. The search covered GitHub code, repositories and issues by entry number and by topic, and the web. It covered the collections of results on this archive listed in the [entry on 806941](../bridge-radius/SOURCES.md#search-on-28-december-2026). Unpublished or poorly indexed work may be missing. We make no claim of priority. The search, proofs and checks were done with OpenAI Codex and Claude. The result has had no external review.
