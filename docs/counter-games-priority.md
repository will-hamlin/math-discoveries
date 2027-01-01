# Prior work on ten counter games

[Home](../README.md) · [Verification](verification.md) · [Other twenty entries](prior-work.md) · [Repository activity](https://github.com/will-hamlin/math-discoveries/activity)

Checked on **31 December 2026 in Denver** (1 January 2027 UTC). The strongest match to a published conjecture is [the six-pile game](#28-six-piles). For a puzzle with a particularly short statement, [the 45 solutions](#54-minimum-move-lists) illustrate the classification of minimum lists.

GitHub's public activity page showed the following pushes to `main`, in Mountain Standard Time, all **p.m. on December 31**. Each time links to the commit that introduced the proof. This dates the repository copies. Who proved something first is a separate question, and an unsuccessful search cannot establish priority.

| Result | Push | What the evidence supports |
| --- | --- | --- |
| [28 Six piles](#28-six-piles) | [3:53](https://github.com/will-hamlin/math-discoveries/commit/372762224aa2349544ffc1554baec8ffcd76551d) | The shift holds for both proposed remainders. No earlier proof located. |
| [32 Seven piles](#32-seven-piles) | [4:31](https://github.com/will-hamlin/math-discoveries/commit/514eccec8d6b1b8492ba8137b22021615cee6acc) | An equal-total family and a large-pile test. The wider problem remains partial. |
| [33 Equality in the length bound](#33-equality-in-the-length-bound) | [5:11](https://github.com/will-hamlin/math-discoveries/commit/8e1b9c1a5b99757ab14af8ff2067171da363a337) | A classification of equality cases for a known bound. |
| [37 A large pile](#37-a-large-pile) | [5:37](https://github.com/will-hamlin/math-discoveries/commit/8a92229cc386e4ed3da3c19cbfcfcbd8c4f9a18e) | An arbitrary-pile threshold. The million-turn example follows from prior work. |
| [43 More piles](#43-more-piles) | [6:11](https://github.com/will-hamlin/math-discoveries/commit/4e4a16f237ea582d2d33f6ccc82e94359fa79f7b) | All move caps. The winners and the four-turn middle case follow from prior work. |
| [46 Parallel lines](#46-parallel-lines) | [6:34](https://github.com/will-hamlin/math-discoveries/commit/4cd4747d8b7b6ac5027002a50d4f50c37233b4e3) | A short answer to Problem 58. Earlier results also imply a negative answer. |
| [49 Nested limits](#49-nested-limits) | [6:43](https://github.com/will-hamlin/math-discoveries/commit/c521d9c498a61efb80b3aa5b515753ec61d34a4c) | No matching formula or classification located. |
| [51 Gold pile](#51-gold-pile) | [6:48](https://github.com/will-hamlin/math-discoveries/commit/2aceae7c3f27d1c401e163d16c9cc80e23f1bb6d) | No matching two-color value formula located. |
| [53 Height test](#53-height-test) | [6:54](https://github.com/will-hamlin/math-discoveries/commit/bd1c10808eebc9bcfc9ed574e6ac226aa3c5f647) | No matching sharp finite test located. |
| [54 Minimum move lists](#54-minimum-move-lists) | [6:58](https://github.com/will-hamlin/math-discoveries/commit/2a6b264c6a735da002a2507e4eaabe8475560818) | No matching minimum-list classification located. The full-game winner is classical. |

## 28 Six piles

[Chikin, Gurvich, Knop, Paterson and Vyalyi, 2021, §2, p. 7](https://math.colgate.edu/~integers/vg4/vg4.pdf#page=7) conjectured that adding two to the three largest piles preserves the winner for totals congruent to 0 or 1 modulo 3. Each move takes one from **exactly three** of six piles. They already gave the counterexample for remainder 2 and proved the all-ones shift in Theorem 3. Adding one everywhere to their example gives the all-positive example.

[Our proof](../results/six-piles/PROOF.md) covers both proposed remainders and classifies every sorted nonnegative addition, including changes of residue. [Minimality and uniqueness](../results/six-piles/lean/Minimal.lean) are separate from exhibiting the example. The [ATLAS formalization](https://github.com/facebookresearch/atlas-lean/commit/37cc059b8c26d6e58c1cf94e3b4b7f5db2d6b2be) treats exactly k of k+1 piles. [Heubach and Dufour](https://arxiv.org/abs/2404.06608) also study other allowed move sizes. The [six-pile remoteness paper](https://arxiv.org/abs/2612.11129) requires **two** selections. None gives the result here.

## 32 Seven piles

[Sánchez Galán and Xu, §4](https://arxiv.org/html/2611.27343v1) already showed that ordered parities fail for exactly two selections from seven piles. Their two totals are 16 and 24. [Our pair](../results/seven-piles/) has **86 on both boards** and belongs to an infinite family with all winning openings specified. The large-pile reduction is theirs. [Our table](../results/seven-piles/PROOF.md) applies to six piles with one or two selections when the largest pile is at least the sum of the other five minus three. For an odd subtotal, one row still uses a reference outcome.

## 33 Equality in the length bound

[Sánchez Galán and Xu, Theorem 3.1 and Lemma 3.2](https://arxiv.org/html/2611.27343v1) give the reduction and lower bound. For the six-pile game above, optimal length is at least half the sum of the total and maximum, rounded down. [Our test](../results/shortest-play/PROOF.md) decides equality and [the shift argument](../results/shortest-play/SHIFTS.md) shows that a global winner-preserving addition in the seven-pile game changes length independently of the seventh input. Both this entry and #32 address parts of §9. Neither gives a general formula for all six-pile lengths or resolves every seven-pile shift.

## 37 A large pile

Let M be the sum outside a largest pile of size n. With one or two selections, [the general bound](../results/pass-length/PROOF.md) adds two turns for two extra counters when n ≥ M−3, for any number of piles. The [shared-counter theorem](../results/pass-length/GRAPH.md) treats arbitrary ranked game graphs with optional combined moves. We found no matching general thresholds.

**The example has an earlier derivation.** Append a pile of size h ≥ n+5 to five singletons and n = 1,000,001. In the exact two-selection game, h can partner any single selection and still dominate the remaining total. Dropping it therefore gives the one-or-two game with identical length. In [Sánchez Galán and Xu, Corollary 8.6](https://arxiv.org/html/2611.27343v1), take s = 5, u = n, f = h. Then t = 2, r = 1 and v = n−2 is odd. The length is 2t+v = **1,000,003**. The difference from the counter total is three, exactly the number of double selections. The corollary likewise covers arbitrary numbers of singletons and one other pile.

## 43 More piles

Allow one through k selections, k ≥ 2. For k, k+1 and k+2 piles of size two, [Gurvich, Heubach, Ho and Chikin, Theorem 2](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=8) gives all three winners. For k+1 piles, complementing a legal selection preserves the set of allowed sizes. Twice applying [Sánchez Galán and Xu, Corollary 8.3](https://arxiv.org/html/2611.27343v1) to the empty board gives the four-turn middle case.

[Our calculation](../results/more-piles/PROOF.md) gives the three lengths 2k, 4 and 2k+2 together, the lengths of all boards with total at most 3k+2, and a sharp two-turn increment when M ≤ n+2k−1. We found no earlier version of the full calculation or the general sharp threshold.

## 46 Parallel lines

[Larsson, Saha and Yokoo, v4, Definition 56 and Problem 58](https://arxiv.org/pdf/2307.12458v4#page=30) ask if eventual repetition on each rational line forces uniform bounds. Their Lemma 18 already describes the one-move losing set. [Our proof](../results/diagonal-period/PROOF.md) reads off the exact earliest start max(0, m−1) on y = x+m for m ≥ 0 with move (1,2), ruling out **every** earlier period at a fixed slope. Conjecture 57 is separate.

We found no explicit earlier answer under this problem number. [Chakrawar’s November 27 translations](https://hexagonmath.org/2611.01142v1), later included in [Miropolskiy’s December 28 family](https://hexagonmath.org/2612.10173v1), also imply a negative answer after a short deduction. [Here is the argument and the two-board check](../results/diagonal-period/RELATED.md). [Liang](https://zenodo.org/records/24741879) and [Jin](https://arxiv.org/abs/2612.10523) address the Figure 17 coloring problem in the same paper. We make no claim to the first counterexample.

## 49 Nested limits

[The problem posed here](../results/nested-colors/PROOF.md) bounds how many counters may be taken from each initial segment of an ordered list of colors. We found no earlier match for the formula for the winner and length for arbitrary increasing limits, the classification of all additions preserving the winner, or the three-color failure with an independent pile. [Slow k-Nim](https://arxiv.org/abs/1508.05777) caps the number of distinct piles touched and removes exactly one from each selected pile. The moves here allow multiple counters of a color.

## 51 Gold pile

[The two-color formula](../results/gold-pile/PROOF.md) evaluates the full Sprague–Grundy value when at most $a$ red counters and at most $k$ counters in total can be removed. The case $a=k$ reduces to ordinary bounded subtraction on the total. For $a<k$ the result gives the sharp maximum (a+1)(k+1−a)−1 and all maximizers. [Chakrawar](https://hexagonmath.org/2611.01142v1) treats two-move and symmetric three-move sets. Those results do not supply the formula for the filled region of legal moves here.

## 53 Height test

[The finite test](../results/height-test/PROOF.md) uses H equal to the smallest number of complete units in a pile. With moves bounded by C units in each coordinate, checking the proposed losses at multiples of d through C+1 units forces the full value H mod d everywhere. One fewer unit can fail. [Chakrawar's reduction](https://hexagonmath.org/2611.01142v1) checks translations in a specific three-move family. [Liu](https://arxiv.org/abs/2612.40476) and [Loevseth](https://hexagonmath.org/2612.09538v1) give single-heap examples in which the losing positions determine the values. The implication from winners to values has precedents. We found no matching sharp box criterion in arbitrary dimension.

## 54 Minimum move lists

**The unrestricted winner follows from Smith's 1966 theorem.** With a separate cap c per heap and a required move in each heap, play stops as soon as any heap is empty. [Boros, Gurvich, Makino and Vyalyi, §1.4](https://arxiv.org/html/2311.02685v1) give [Smith's minimum rule](https://doi.org/10.1016/S0021-9800%2866%2980005-4). For a single heap write x = q(c+1)+r with 0 ≤ r ≤ c. Its optimal length is 2q if r = 0 and 2q+1 otherwise. At a positive multiple each move leaves the previous block, and elsewhere the only losing option is the multiple at the start of the block. Taking the minimum length gives exactly the full game's losing condition.

[Our proof](../results/all-piles/PROOF.md) also gives the full nim-value and classifies all shortest fixed subsets preserving the winner. A subset can tie choices across piles, so Smith's independent component rule no longer suffices. With maximum cap K, the minimum is K moves. Ordering the rows by one maximum-cap pile forces each column to be a restricted growth string using every label through its cap. The [count by set partitions](https://mathworld.wolfram.com/RestrictedGrowthString.html) is standard. The game-specific conclusion is the exact correspondence, giving [45 lists](../results/all-piles/45-move-lists.csv) for caps 10 and 9.

## Scope of the search

We screened the Google Scholar citing records available for [Chikin et al.](https://scholar.google.com/scholar?cites=7493819944271901211) (19), [Sánchez Galán and Xu](https://scholar.google.com/scholar?cites=12306956562161645212) (1) and [Larsson et al.](https://scholar.google.com/scholar?cites=10980634892014304128) (8). Counts are records, including duplicates and irrelevant hits. We read the closest matching statements, checked the game conventions and compared examples. The paper numbering for Problem 58 refers to the public v4 text. We could not inspect the journal text through the publisher's challenge page.

The searches used arXiv, Hexagon, Zenodo, GitHub, MathOverflow and the local status index. The individual notes below preserve the queries from the initial review. Additional checks on December 31 included the following terms.

* [Six piles](../results/six-piles/STATUS.md), [seven piles](../results/seven-piles/STATUS.md) and [equality](../results/shortest-play/STATUS.md) — “P-shift” with “exact slow”, “slow 2-Nim” with “seven” and “remoteness”, and the numerical vector “0,0,0,2,2,2”.
* [One large pile](../results/pass-length/STATUS.md) and [general caps](../results/more-piles/STATUS.md) — “slow Moore”, “selective compound” with “remoteness”, and “slow k-Nim”.
* [Line periods](../results/diagonal-period/STATUS.md), [nested limits](../results/nested-colors/STATUS.md) and [gold](../results/gold-pile/STATUS.md) — “strongly eventually periodic”, “Problem 58” with “subtraction games”, “vector subtraction”, “polymatroid”, “red” and “blue” with “subtraction game”.
* [Height test](../results/height-test/STATUS.md) and [minimum move lists](../results/all-piles/STATUS.md) — “minimal” with “subtraction games” and “Sprague-Grundy”, “conjunctive compound” with “remoteness”, and “restricted growth”.

The review found no specific unresolved objection to the ten proofs. Search engines can miss recent manuscripts, translations, comments and private work. Several general web queries encountered traffic checks. We used the specialist indexes and public source files directly. The [verification record](verification.md) describes what was checked mechanically in this repository.
