# Which statement is affected?

Checked 31 December 2026 in Denver, 1 January 2027 UTC.

## The question in the paper

Steven Byrnes, [*Poset Game Periodicity*, INTEGERS 3 (2003), G03](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=4), studies a finite part and two infinite chains. In [§5, Lemma 10](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=13), solving a periodic column includes calculating a start and a period, together with a finite list of values. The proof proposes checking candidate solutions symbolically. The [third direction in §6](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=15) asks about explicit bounds in particular cases.

The paper does not specify a programming language or an effective input representation for an infinite order. We examine the uniform interpretation in which comparisons on the two indexed chains are given by a terminating program. The obstruction applies even to a fixed primitive recursive family, with a single integer parameter. It also applies with a known valid period and with the *least* period given in advance.

The qualitative periodicity theorem holds in every example here. For a fixed game the cutoff can be built into its answer table. Nor does the example preclude an effective answer from a more informative finite description. [Formulas in a decidable theory](FORMULAS.md) are one sufficient choice. In particular the problem of computing explicit bounds for a particular structured family such as [three-row Chomp](../chomp-periods/) remains meaningful.

## Related work

* [Stephen A. Fenner and John Rogers, *Combinatorial Game Complexity: An Introduction with Poset Games*, pp. 24–25](https://arxiv.org/pdf/1505.07416#page=24), discuss the two independent chains and distinguish polynomial time for a fixed family from uniform polynomial time when the finite part varies. Here the finite part is fixed, the comparison program varies, and the requested output is the onset of the whole infinite pattern. Evaluating an individual finite position remains effective.
* The bounded-simulation argument and undecidability of halting are standard. The [bounded evaluator](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/PartrecCode.lean) and the [halting theorems](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/Halting.lean) come from mathlib.
* The part to compare for priority is the explicit single-comparison game, with fixed shortest period four for ordinary losing positions, and the distinction between computing a value and certifying the start. Searches of the article, its title, the lemma, two-chain poset games, periodicity, computability, halting and symbolic bounds, including arXiv full-text search, did not turn up this construction. This is neither a priority determination nor external peer review.

## Verification boundary

[Board](lean/Board.lean) proves that the recursive two-chain moves describe actual deletions of upper cones. [Pattern](lean/Pattern.lean), [Stripe](lean/Stripe.lean), [Four](lean/Four.lean) and [Onset](lean/Onset.lean) establish the required game formulas. [Uniform](lean/Uniform.lean) gives the order presentation and first computability obstruction. [Least](lean/Least.lean) and [Output](lean/Output.lean) give the common least period, primitive recursive pointwise evaluation and impossibility of semideciding a start of zero. [Play](lean/Play.lean) proves the ordinary win/loss statement with a separate pile of three, directly from the normal-play recursion.

The [proof in prose](PROOF.md) uses binary xor to shorten the game calculation. Lean checks the needed formulas directly without that shortcut. The [positive result for definable comparisons](FORMULAS.md) uses the published periodicity theorem and is a written argument only. The finite [Python check](verify.py) illustrates the formulas. It cannot test undecidability.
