# Prior work and scope

30 December 2026 UTC. We considered slow Moore Nim with arbitrary
nonnegative pile sizes and cap equal to the number of piles. The
external bank is a disjunctive sum with a Nim heap. The questions
concern labeled choices, winning-move counts, and the maximum possible
score. We formulated the particular questions here.

**Partly solved at the start.** [Gurvich, Heubach, Ho and Chikin,
Slow k-Nim, INTEGERS 20 (2020), G3](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7)
give the all-even losing criterion in Theorem 2 and the two-pile
score in Theorem 1. Their three-pile formula has cap two. The
[earlier version](https://arxiv.org/abs/1508.05777) has different
numbering. [Gurvich and Naumova](https://arxiv.org/abs/2611.14546)
study an exact number of selections. [Beideman, Bowen and Müyesser](https://math.colgate.edu/~integers/ug4/ug4.pdf)
discuss related selective compounds. A separate bank move here cannot
be combined with a move on piles.

In this repository the earlier thin-trees argument proved the long-chain
pair lemma for arbitrary games and the powers-of-two example.
The three-piles result gives a rule for every triple. Both are
internal work. The current proof specializes the earlier pair argument.
The one-short theorem, the order of the pair with one odd pile,
the counting law with an arbitrary base and the exact Pascal family
are the subjects of this note. The full maximum criterion without
a growth hypothesis is outside its scope.

No matching solution of these precise counting and boundary questions
or specific objection was found in the indexed material inspected.
The search is limited, and we do not claim priority, peer review or
the resolution of a named open conjecture.

## Search record

The initial checks of the maximum and balancing questions were part
of the same slow Nim search as the three-pile formula. The last four
queries below concern the count found during the investigation.

```text
"selective compound" impartial game maximum Grundy value sums option degree length paths superincreasing mixed slow Nim forests sharp bound
"slow Nim" "selective" compound all piles Sprague Grundy piles equal Hamming length large power of 2 variants
python skills/check-if-solved/scripts/status_lookup.py search "slow Nim"
"slow Nim" "Sprague-Grundy" maximum values distinct moves all piles at most k n=k
tree LinkStones powers of two minimum length maximal score maximum value 2^n-1 every subset pile slow Nim
"selective compound" impartial games "maximum" powers of two pile every subset slow Nim arxiv
"slow k-Nim" 1508.05777 "Grundy" conjecture solved forum comments upper bound gap error n=k 2026
"slow Nim" "n = k = 3" conjecture proof forum solution error Lean site:github.com OR site:zenodo.org OR site:mathoverflow.net
"slow k-Nim" "n = k" Sprague Grundy function 3 problem new proof 3D cited by Gurvich Ho 1508.05777
"slow nim" atlas lean formal proof solved rule k n cases 3 "Sprague" github "3" Deicyde
"slow Nim" "binomial" winning moves one per pile Pascal triangle all piles Grundy superincreasing word pile
"Slow Moore Nim" "superincreasing" Sprague Grundy one token each game Nim binomial slow k-Nim 2026 maximal value
"slow k-Nim" "Pascal" selective compound piles Nim maximal value winning moves counting game conjecture solved proof github
"selective compound" "Grundy" winning options slow Nim binomial coefficient power of two piling game counting winning moves
```
