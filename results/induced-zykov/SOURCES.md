# Sources, scope and checks

[Result](README.md) · [Proof](PROOF.md)

## The question

David Galvin and Phillip Marmorino, [*Counting independent sets in regular graphs with bounded independence number*](https://arxiv.org/abs/2410.19959), 25 October 2024. See the [definitions on pages 2–3](https://arxiv.org/pdf/2410.19959v1#page=2), [construction goal on page 7](https://arxiv.org/pdf/2410.19959v1#page=7) and [Question 6.3 on pages 27–28](https://arxiv.org/pdf/2410.19959v1#page=27).

- The input promises the existence of at least one graph of the stated order and regular degree with independence number **at most** the given bound.
- The output can be any graph meeting those conditions and containing the specified graph as an **induced** subgraph.
- Theorems 4.6, 4.7, 5.2 and 5.3 in the preprint give constructions under additional numerical hypotheses. For example, at $`(19,6,4)`$ the odd-order lower bound in Theorem 4.7 is $`2(2+3)=10`$, larger than six.
- Questions about the maximum count in §6, including the independent-set conjecture numbered 6.2, do not follow just from existence of these graphs.

## Background and credit

Our proof uses standard ideas from graph factors. See [Anstee’s notes on fractional matchings](https://personal.math.ubc.ca/~anstee/math523/523fractionalmatching.pdf) for the double-cover flow. We give the cut argument, parity correction and realization of cell totals in [the flow lemma](FLOW.md).

Under complementation, a bound on independence becomes a forbidden clique. Maximizing the regular degree with a forbidden clique is a classical regular Turán problem. Caro and Tuza, [*Regular Turán numbers*](https://ajc.maths.uq.edu.au/pdf/78/ajc_v78_p133.pdf#page=3), *Australasian Journal of Combinatorics* 78 (2020), 133–144, give several cases. In particular their [published proof on page 139](https://ajc.maths.uq.edu.au/pdf/78/ajc_v78_p133.pdf#page=7) already uses the complement of a triangle and a five-cycle at order eight. That exception is missing from the [earlier preprint formula](https://arxiv.org/pdf/1911.00109v1#page=3). The order-eight example here is a known graph.

See also Gerbner, Patkós, Tuza and Vizer, [*Some exact results for regular Turán problems for all large orders*](https://doi.org/10.1016/j.ejc.2023.103828), *European Journal of Combinatorics* 117 (2024), Theorem 1.2. Our target prescribes the degree and an induced subgraph simultaneously. The [proof](PROOF.md) gives a common-neighborhood argument for the classical triangle-free degree bound and derives the feasibility conditions directly.

As of 28 December 2026, searches of the original sources, citation records, preprints and public mathematical repositories found no earlier general answer to Question 6.3. Will Hamlin used OpenAI Codex for research, construction, proof writing and verification. The [Lean proof](../../formal/) checks the formal statements. There has been no external review, and we make no claim of historical priority.

## Reproducible checks

All ranges below are inclusive. From this directory run

```sh
python -B verify.py --through 64
python -B cuts.py
```

- [verify.py](verify.py) enumerates all 47,059 labeled positive-degree regular graphs of orders 2 through 8 and determines their independence numbers by branching. It checks the feasibility classification against those facts, including the negative cases.
- The larger run considers every triple with $`2\le n\le64`$, $`1\le d<n`$ and $`1\le a\le\min(\lfloor n/2\rfloor,n-d)`$. The criteria exclude 12,341 triples. The generator produces **20,427 graphs**, each validated by [check.py](check.py). The larger exclusions rely on the mathematical proof. Direct independent-set enumeration also checks every constructed graph through order 13.
- [cuts.py](cuts.py) directly checks **7,768,640** double-cover inequalities. It takes $`3\le a\le7`$ and $`a\le s\le y\le30`$, testing every subset of the left cells at the dense endpoint. When $`y-s\le1`$ it tests the low endpoint too. It uses the full minimum over the right cells, independently of the reductions in the proof.
- The shorter default command `python -B verify.py` uses order 24 and 104,512 cut checks. It also tests both rounding directions on paired odd circuits and tests whether the checker rejects damaged certificates.

The finite checks support debugging. The [proof for unbounded orders](PROOF.md) uses the [dense cut inequalities](DENSE.md) and the [integrality argument](FLOW.md). [`Zykov.galvin_marmorino`](../../formal/Zykov/Question.lean) covers the full implication, including the empty graph and zero-degree boundary cases. See the [build and audit instructions](../../formal/README.md).
