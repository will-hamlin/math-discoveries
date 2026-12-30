# Prior work and scope

30 December 2026 UTC. Our question is whether the maximum score
in normal slow Moore Nim with every pile eligible requires an odd
smallest pile, even others and growth beyond the preceding total
at each step. We also tested whether the largest-pile or one-odd
conditions alone were necessary. Piles are nonnegative, the
selection must be nonempty and exactly one is removed from each
chosen pile. The separate Nim bank is an outcome test.

**Partly solved before the search.** [Gurvich, Heubach, Ho and Chikin,
Slow k-Nim, INTEGERS 20 (2020), G3](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7)
prove the two-pile formula in Theorem 1 and the all-even test when
all piles may be chosen in Theorem 2. Their three-pile case in
Theorem 1 has cap two. The [2015 preprint](https://arxiv.org/abs/1508.05777)
uses different numbering. [Slow Exact Nim](https://arxiv.org/abs/2611.14546)
fixes the number of piles selected per move, which changes the game.

The three-piles result in the same repository uses cap three and
proves that the odd/even/even and growth requirements are necessary
and sufficient in that case. The earlier pile-codes result shows
sufficiency for all dimensions and necessity under a weak growth
hypothesis. The present counterexamples concern the proposed
**unrestricted converse**. They are consistent with all the
results above.

The original status check preceded the work on the maximum-score
question. Here are the relevant queries from that search. No matching
resolution or specific objection to this formulation was found in the
material reviewed. These are our own conjectures. We claim neither
publication priority nor a resolution of someone else's open problem.

```text
"LinkStones" Grundy minimum order trees bounded degree maximum values vertices lower upper bound 2026 2025
"LinkStones" diameter maximum degree complexity arxiv 2612.31793 Shinoda blanks cited by forum discussion comments tree puzzle
"selective compound" impartial game maximum Grundy value sums option degree length paths superincreasing mixed slow Nim forests sharp bound
python skills/check-if-solved/scripts/status_lookup.py search "slow Nim"
"slow Nim" "Sprague-Grundy" maximum values distinct moves all piles at most k n=k
tree LinkStones powers of two minimum length maximal score maximum value 2^n-1 every subset pile slow Nim
"selective compound" impartial games "maximum" powers of two pile every subset slow Nim arxiv
"Slow Nim" "n=k" SG lex values 2026 2025 maximum all n piles subset 2^n-1 theorem
"Slow Nim" maximal Grundy value proof counterexample Lean forum site:github.com OR site:zenodo.org 2026
"slow k-Nim" 1508.05777 "Grundy" conjecture solved forum comments upper bound gap error n=k 2026
"Slow Moore Nim" misere all 3 piles exact formula 2025 2026 king Nim 3D proof SG result 1508.05777
"slow Nim" "binomial" winning moves one per pile Pascal triangle all piles Grundy superincreasing word pile
"Slow Moore Nim" "superincreasing" Sprague Grundy one token each game Nim binomial slow k-Nim 2026 maximal value
"slow k-Nim" "Pascal" selective compound piles Nim maximal value winning moves counting game conjecture solved proof github
```
