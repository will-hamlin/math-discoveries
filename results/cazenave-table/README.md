# Lean proofs for four rows of Cazenave’s table

[Row 1](ROW-1.md) · [Row 10](ROW-10.md) · [Row 11](ROW-11.md) · [Row 22](ROW-22.md) · [Lean](../../formal/Cazenave.lean) · [Python check](verify.py)

**These four questions were settled first by Wangchaohong Ke.** Ke’s [solutions to the table](https://github.com/aaddbda/cazenave-spectral-disproofs-lean) were public on 25 December 2026, before the proofs here were written. This entry adds complete Lean proofs of all four answers, together with two extensions described below.

The questions come from Table 1 of Tristan Cazenave, [*Lemmas and Conjectures in Spectral Graph Theory*](https://arxiv.org/pdf/2611.03879v2#page=3). For a connected simple graph on $`n\ge2`$ vertices, write $`R=\sum_{uv\in E}(d_ud_v)^{-1/2}`$ for the Randić index, $`\rho`$ and $`\lambda_2`$ for the two largest adjacency eigenvalues, $`r`$ for the radius, $`D`$ for the diameter and $`\Delta`$ for the maximum degree. Logarithms are natural.

| Row | Question | Answer proved in Lean |
| ---: | :--- | :--- |
| [1](ROW-1.md) | Is $`n-1+\lambda_2\le R^2`$? | **Yes.** Equality holds exactly for stars on at least three vertices. |
| [10](ROW-10.md) | Is $`\rho+\log r\le2R`$? | **No.** For every fixed radius, the infimum of $`2R-\rho`$ is 1. Only complete graphs attain it. |
| [11](ROW-11.md) | Is $`r+\log\rho\le1+R`$? | **Yes**, and in fact $`r+\log\Delta<1+R`$. |
| [22](ROW-22.md) | Is $`D+\log\rho\le2R`$? | **Yes**, and in fact $`D+\log\Delta<2R`$. |

In row 1 the paper has the rank of the Laplacian, which is $`n-1`$ for a connected graph.

## What is added

- **Lean proofs of the whole statements.** The formal statements use mathlib’s graphs, radius, diameter and matrix eigenvalues, with no assumptions left to a written argument.
- **A more elementary proof for row 1**, with the equality cases. It deletes one vertex of maximum degree and avoids the theorem on negative square energy used by Ke.
- **The exact infimum for row 10** at every radius. The bound therefore fails for every radius $`r\ge3`$, on infinitely many graphs.

The $`\log\Delta`$ forms are a small change. Ke’s argument already bounds $`\log\Delta`$ in row 22. In row 11 it does so except at maximum degrees 4 to 7, where it uses a separate estimate of $`\rho`$.

## Prior work

| Row | Ke’s result | Ke’s machine check |
| ---: | :--- | :--- |
| 1 | A proof using negative square energy and a split by maximum degree | Lean checks one scalar step. Python checks orders 2 to 5. |
| 10 | Nearly the same radius 3 counterexample, of order $`a^2+4`$ for $`a\ge6600`$ | Lean checks the quadratic form at $`a=10000`$. |
| 11, 22 | Computer-assisted proofs | Lean checks scalar and finite-sum steps. Python checks the finite tables. |

See Ke’s [main paper](https://github.com/aaddbda/cazenave-spectral-disproofs-lean/blob/d3064626562f54f56284282a20787edd77647d69/paper/cazenave_batch_disproofs.pdf), the [paper on rows 11 and 22](https://github.com/aaddbda/cazenave-spectral-disproofs-lean/blob/d3064626562f54f56284282a20787edd77647d69/spectral/paper/path.pdf) and the [Zenodo record](https://doi.org/10.5281/zenodo.25622464). The repository states which parts are outside its Lean files. We compared the statements and methods and did not verify Ke’s proofs.

The arguments for rows 11 and 22 are close to Ke’s. Both use a long induced path measured from a carefully chosen center, following Erdős, Saks and Sós. Both charge the loss on that path to the edges leaving it and sum over nearby distance layers. The counterexample for row 10 is the same construction with different sizes.

Row 10 is also the subject of an open [trureturing issue](https://github.com/the-omega-institute/trureturing/issues/45246) from 17 December. In the [author’s archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip) dated 15 December, the four rows are entries 635953, 2595014, 1360085 and 1997315, all marked open. Each proof page cites the results it builds on. The proofs, formalization and checks were done with OpenAI Codex and Claude. They have had no external review.

## Check it

From the repository root, run

```sh
python -B results/cazenave-table/verify.py
python -B verify.py --cazenave
```

- [Python](verify.py) tests all four inequalities on every connected labelled graph with at most six vertices, evaluates the row 10 counterexamples with rational bounds, and rebuilds the polynomial tables in rows 11 and 22. It samples the finite table of row 11 numerically. It uses only the standard library.
- [Lean](../../formal/Cazenave.lean) proves the general theorems and needs the [mathlib setup](../../formal/).

| Row | Formal statement | Proof |
| ---: | :--- | :--- |
| 1 | [`RankQuestion.Statement`](../../formal/Cazenave/RankQuestion.lean) | [`RandicGap.Removal.answered`](../../formal/Cazenave/Result.lean) |
| 10 | [`TailQuestion.Goal`](../../formal/Cazenave/TailQuestion.lean) | [`CliqueTails.answered`](../../formal/Cazenave/TailAnswer.lean) |
| 11 | [`RadiusQuestion.Statement`](../../formal/Cazenave/RadiusQuestion.lean) | [`RadiusGap.answered`](../../formal/Cazenave/RadiusAnswer.lean) |
| 22 | [`DiameterQuestion.Statement`](../../formal/Cazenave/Question.lean) | [`DiameterGap.answered`](../../formal/Cazenave/Answer.lean), and [`degree_answered`](../../formal/Cazenave/DiameterDegree.lean) for the maximum degree |

[Back to the catalogue](../../CONTENTS.md)
