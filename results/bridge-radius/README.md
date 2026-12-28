# The second eigenvalue can exceed the Randić index minus log radius

[Proof](PROOF.md) · [Lean theorem](../../formal/Cazenave/BridgeAnswer.lean) · [Python check](verify.py) · [Source and prior work](SOURCES.md)

**The claim.** Entry 806941 in the [Duhamel–Cazenave archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip) proposes that every connected simple graph on at least two vertices satisfies

```math
\lambda_2\le R-\log r .
```

Here $`\lambda_2`$ is the second largest adjacency eigenvalue, $`R=\sum_{uv\in E}(d_ud_v)^{-1/2}`$ is the Randić index, $`r`$ is the radius and the logarithm is natural.

**Counterexample.** Take two complete graphs $`K_{29}`$. Delete one edge $`ab`$ from each. Join the two vertices called $`a`$ by an edge. This graph has 58 vertices and radius 3.

| Quantity | Value |
| :--- | ---: |
| $`\lambda_2`$ | 27.90187… |
| $`R`$ | 28.99967… |
| $`R-\log 3`$ | 27.90106… |

The same construction with $`K_k`$ breaks the bound for **every** $`k\ge29`$. As $`k`$ grows, the violation approaches $`\log3-1\approx0.0986`$.

**Why it works.** Two large cliques joined by an edge have $`R-\lambda_2`$ close to 1. Deleting $`ab`$ makes $`b`$ one step farther from the other clique, which raises the radius from 2 to 3 while barely changing $`R`$ or $`\lambda_2`$. Since $`\log3>1`$, the bound fails once the cliques are large enough.

**How far this goes.** The example is a small change to a known one. The source paper already uses two cliques joined by an edge to show that $`R-\lambda_2`$ can approach 1, and the archive already refutes $`\lambda_2\le R-\log3`$. The new step is reaching radius 3. We do not claim that 58 is the smallest possible order. It is the smallest order that works in this family.

## Check it

From the repository root, run

```sh
python -B results/bridge-radius/verify.py
python -B verify.py --cazenave
```

- [Python](verify.py) builds the graphs for $`3\le k\le80`$, measures every distance and compares exact rational bounds. The inequality holds in this family for $`k\le28`$ and fails for $`29\le k\le80`$. It uses only the standard library.
- [Lean](../../formal/Cazenave/BridgeAnswer.lean) proves the failure for every $`k\ge29`$, including connectedness, radius 3 and diameter 5. It needs the [mathlib setup](../../formal/).

[Back to the catalogue](../../CONTENTS.md)
