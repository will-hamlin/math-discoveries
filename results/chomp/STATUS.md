# Source, scope and checks

Checked 31 December 2026 in Denver, 1 January 2027 UTC.

## The source question

Arnav Garg, [Structural Results for 4 x n Chomp, version 2](https://arxiv.org/abs/2604.25952v2), revised 21 May 2026. [Remark 2](https://arxiv.org/pdf/2604.25952v2#page=4), [§7.2 and §8 question 1](https://arxiv.org/pdf/2604.25952v2#page=9) ask about existence after the author proves uniqueness in Lemma 1. We read this as asking whether, for all sufficiently large $a$, every $a\ge b\ge c\ge0$ has at least one losing completion $0\le d\le c$. In fact a strict majority fail for every $a\ge3$. The [reply bound](PROOF.md#a-separate-obstruction-for-wide-gaps) also handles the reading with $b,c$ fixed.

The proof of uniqueness by cutting the varying coordinate works for all four coordinates. In particular two losing boards cannot have the same last three entries and different first lengths. This corrects Remark 1. [MathDB's entry on uniqueness](https://mathdb.com/p/x43c37d1b871/unique-extension-conjecture-for-4-n-chomp) mixes the two projections. We use the source paper's existence question.

## Earlier work

* The two-row Chomp strategy is classical. [Xinyu Sun (2002), pp. 2-3](https://math.colgate.edu/~integers/cg1/cg1.pdf#page=2) discusses two-row positions and patterns with fixed short rows. In particular Sun's difference coordinates $[2,2,3+2x,4]$ and $[2,2,4+2x,2]$ give the alternating gaps at $(c,d)=(4,2)$. The counterexample uses the two-row strategy directly.
* [Steven Byrnes (2003)](https://math.colgate.edu/~integers/dg3/dg3.pdf) establishes general periodicity results for poset games, including Chomp. The [fixed-tail calculation](PERIOD.md) supplies a specific state return, a minimal period for an extension predicate and two infinite families separated by a shift of 112. General eventual periodicity predates this note.
* [Erez Sheiner (2026)](https://arxiv.org/abs/2605.23837) proves uniqueness of the winning opening in rectangular **three-row** Chomp. That problem is separate. We make no claim about a full solution to rectangular Chomp.

The all-width majority bounds and the specific period-96 example are the results to compare for priority. Searches included the paper identifier and author, extension existence, losing prefixes, counts of P-positions, fixed tails, four-row Chomp, the period-112 conjecture and period 96, including GitHub, MathDB and arXiv. The refreshed local index had no entry for the identifier or period-112. We found no earlier source for those exact bounds or the period-96 comparison. This search cannot establish priority. The existence obstruction is an elementary consequence of a known strategy.

## Computational comparison

[Garg's published statistics](https://github.com/gargarnav/chomp-4xn-v2/blob/df310112cf0b81804c275cd76bfc53870146540e/findings/a_stats_3000.csv) start at width 200. We reconstructed the losing positions up to width 500 using the gap recurrence in [tails.py](tails.py). There are 4,316,097 of them, matching the [reported total](https://github.com/gargarnav/chomp-4xn-v2/tree/df310112cf0b81804c275cd76bfc53870146540e).

For each of the 301 overlapping widths we compared the count, the median of $d/a$ and the HIGH/LOW classification. For an exact comparison, multiply the published floating-point median by $2a$ and round to the nearest integer. This recovers twice the median of the integer $d$ values. The digest in [verify.py](verify.py) is of the 301 normalized reference rows, sorted by increasing $a$, without a header. The comparison agrees on every row. We did not reconstruct the data for widths 501 to 3000.

The paper's [§4.7](https://arxiv.org/pdf/2604.25952v2#page=7) discusses limiting ratios against a background of per-width medians. Our individual-board counterexamples impose no conclusion on those medians. Likewise the period calculation tests exact translations. It does not assess the reported accuracy of the statistical predictor or settle the asymptotic width of an envelope.
