# Status check for the duration questions

**[Follow-up on prior work](../../docs/counter-games-priority.md#33-equality-in-the-length-bound).** This is a classification of equality cases in a bound of Sánchez Galán and Xu.

Searches on 31 December 2026 UTC, continuing the [original source review](../seven-piles/STATUS.md). Positions are sorted, normal play is used and remoteness means that the winner plays as fast as possible while the loser delays defeat.

## Statements and evidence

[Sánchez Galán and Xu](https://arxiv.org/abs/2611.27343) ask in [Section 9](https://arxiv.org/pdf/2611.27343#page=17) for an explicit evaluation of Moore remoteness on six piles, a test between the two candidate exact values in the unsolved even region on seven piles, and whether every global seven-pile P-shift is additive for remoteness. Theorem 3.1 gives the reduction, Lemma 3.2 the lower bound and Theorem 6.3 the classification of shifts in five and six exact piles. Those are public preprint arguments (level 3). The paper also evaluates the projection with only five Moore piles, equivalent to setting a pile to zero here.

**Partly solved.** We studied two restricted questions. When does the six-pile Moore game attain the integer lower bound, equivalently when does the smallest admissible seventh pile already attain the projection value? For a global seven-pile shift, can the increase in length depend on the last input pile, and where could it differ from half the total increment? We found no matching classification or timing theorem before starting. We treat these as our own subproblems. The whole seven-pile problem is not claimed solved.

The earlier [Gurvich, Heubach, Ho and Chikin paper](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=10) (refereed, level 5) includes the relevant five-pile outcome test and examples that invalidate a parity-only test in six piles. The [2024 remoteness paper](https://math.colgate.edu/~integers/yg1/yg1.pdf) concerns smaller exact games. The [2026 treatment of exact slow 2-Nim on six piles](https://arxiv.org/abs/2612.11129) has a different move set from the six-pile projection. No competing proof or specific objection surfaced in the sources searched. Coverage of private work and unindexed discussions is incomplete. The search does not establish priority.

The present Lean replay also proves the lower bound and largest-pile reduction directly from the recurrence. We credit these results to the authors above. The new claims are the classification, its consequences and the restrictions on global shifts. See [PROOF](PROOF.md) and [SHIFTS](SHIFTS.md).

## Search log

Local records returned zero exact matches for “slow Nim remoteness” and “slow Moore”. The three matches for “P-shifts” were unrelated. The seven-pile review linked above records earlier technical and plain-language queries. Follow-up searches used the following terms.

```text
"slow 2-Nim" "remoteness" eventual period 2 largest pile arithmetic Moore general 2025 2026
"remoteness" "Moore's slow" Nim 2611.27343 P-shifts additive translation seven heaps general number of piles
"P-shift" Nim "Smith" all n remoteness preserves winner general solution Galan Xu 2026 site:arxiv.org
largest pile dominates count slow Nim always adding two counters one pile winner remoteness proof Mathoverflow discussion forum
remoteness "2611.27343" github zenodo lean slow nim solution conjecture question review gap shift
"slow k-Nim" "remoteness" periodicity longest pile outcome shifts exact seven 2026 corrections
"Moore" "slow 2-Nim" remoteness lower bound equality cases earliest saturation six piles largest T(z) Lemma 3.2
"remoteness" exact slow Nim six-pile Moore fast positions achieving minimum lower bound -cryptography 2025 2026
"2611.27343" earliest saturation lower bound sharp six piles Moore paired parity counterexample GitHub proof
when does the largest heap reach full remoteness "slow Nim" seven piles saturation maths discussions mathoverflow 2026
```
