# Status of the large-pile questions

**[Follow-up on prior work](../../docs/counter-games-priority.md#43-more-piles).** Earlier results give all three winners and the four-turn middle case. The general calculation and the sharp threshold are separate.

Checked on 31 December 2026 in Denver.

1. For any number of piles in slow Moore Nim, remove one token from each of one or two nonempty piles. Write M for the total outside a designated pile of size n. Is D(n+2)=D(n)+2 for optimal normal-play length whenever n is sufficiently large in terms of M? Does n at least M minus three suffice when the designated pile is largest? **Partial results for small dimensions and special families.** These questions extend the six-pile calculation in [the preceding work](../seven-piles/PROOF.md) from outcomes to lengths and to arbitrary dimension. Theorem 3.1 and Section 9 of [Sánchez Galán and Xu](https://arxiv.org/pdf/2611.27343#page=17) (public proof, level 3) relate exact slow 2-Nim to the Moore game in one lower dimension and ask for the six-pile Moore length. [Gurvich and Naumova](https://arxiv.org/abs/2612.11129) (level 3) study exact slow Nim with two-pile moves on at most six piles. Corollary 8.6 of Sánchez Galán and Xu also [covers one arbitrary pile alongside any number of singletons](../../docs/counter-games-priority.md#37-a-large-pile). Neither paper gives the proposed dimension-free threshold. The [Slow A-Nim paper by Heubach and Dufour](https://www.researchgate.net/publication/404144808_On_the_mathcalP-positions_of_some_infinite_families_of_Slow_A-Nim) studies outcomes for other move sets, including the two extreme choices of one or all piles. [Gurvich and Naumova](https://arxiv.org/abs/2612.25516) address game classes related to normal and misère values.
2. More generally, take an acyclic game graph, a counter of size n, and allow a turn to decrease just the counter, take an edge, or take an edge and decrease the counter. Every edge can be played without using a counter. A specified subset can also be played while using a counter. Is there a uniform period-two law for the winner and optimal length in terms of the maximum path length? What is the sharp universal threshold? **No solution found.** This is our own generalization. We found no matching preprint, formal proof, open objection or competing claim in the results inspected. A game where each player has a private pass uses different rules.

3. If up to k piles may be used for any fixed positive k, is there a period-two threshold in terms of M independent of the number of piles? **No matching general length bound found.** The [2020 Slow k-Nim paper](https://math.colgate.edu/~integers/ug3/ug3.pdf) (refereed, level 5) studies these rules, with formulas in particular parameter ranges and counterexamples to parity tests. Exact slow Nim requires exactly k piles. The general arena question above allows arbitrary choices of which moves can combine with spending one counter.

4. Is the sharp period threshold M minus 2k plus 1 for every cap k at least two? Can all losing positions and their optimal lengths be classified when the sums of pile sizes truncated at two and three are at most 2k+4 and 2k+6, respectively, for k at least five? **No matching general result found.** These are extensions of our own [two-pile move theorem](../pass-length/). The original [Slow k-Nim article](https://math.colgate.edu/~integers/ug3/ug3.pdf) treats the all-even condition and parity descriptions for small dimensions. Theorem 2 on page 8 includes the k+1 and k+2 pile cases. We derive the needed facts from the rules. Neither it nor the related papers above give the proposed range of game lengths. We found no relevant competing solution or outstanding objection in the searches checked. This is a limited search, with no claim of priority.

5. Can the exact losing test and the lengths be extended through total 3k+2 for every cap k ≥ 2? Do k, k+1 and k+2 piles of two have lengths 2k, 4 and 2k+2? Can either of two large piles be shifted independently? **No matching general formula found.** These are questions posed in this investigation. The all-even outcome and the special parity tests for fixed numbers of piles are established in [Gurvich, Heubach, Ho and Chikin, Theorem 2](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=8) (level 5). The [2024 paper on remoteness](https://math.colgate.edu/~integers/yg1/yg1.pdf) (level 5) concerns moves of exactly k on k+1 piles. The game here allows one through k. Neither the papers checked nor searches for counterexamples and recent claims revealed a resolution of these general length questions. We make no claim of priority.

The results in [PROOF.md](PROOF.md) extend question 4 to the larger region in question 5. We also give a direct elementary proof of the three lengths. All claims refer to normal play.

The local status collections had no matches for “slow k-Nim”, “slow Moore Nim” or “remoteness”. Searches included recent publications, discussions, proof archives and counterexamples.

```text
"Moore" "slow" nim "remoteness" largest heap period bound any number of piles +2
"Moore" "slow" nim adding 2 to largest pile sum period last pile 2026
"slow Nim" "periodicity" last pile period two Smith remoteness proof 2026 github
"slow Moore Nim" solved largest pile period shift arxiv Zenodo 2026 error comment
"Moore" "remoteness" "slow" Nim n piles results period game length December 2026 proof
"On the" "positions of some infinite families of Slow" Nim pdf A-Nim P positions arxiv
"Slow A-Nim" Moore Nim arxiv 2026 period remoteness "P-positions"
"slow" "Nim" remoteness "Moore" polynomial formula arxiv comments counterexamples multiple piles December 2026
"remoteness" "passes" combinatorial games impartial games periodic recurrent pass outcomes Smith Nim period 2 general
"pass" "Smith remoteness" selective compound play nim large pile period two hypergraph
pile pass counters finite DAG "Slow Nim" hypergraph outcomes period remoteness arxiv proof comments GitHub
"Moore" "slow" arbitrary k game remoteness period maximum pile shifts conjecture slow k-Nim sorted last heap
"Slow Moore" "remoteness" largest pile "k" period 2026 upper bound papers
slow k-Nim remoteness duration plus two tokens last pile at most k Moore counting moves theorem GitHub Zenodo comment proof
"Slow k-Nim" arbitrary piles "P-positions" k+1 odds two odd pile sizes 2k+2 theorem 2026
"slow Moore" Nim "odd" k+1 n k+2 number piles P positions 2026 full classification arxiv 2k+2
"slow" "Moore" k-Nim "P-positions" "remoteness" cases 2026 dimensions proof alleged formula "large"
P positions "slow k-Nim" n piles odd even all ones twos proof 2026 theorem k=3 heap "pass" counterexample GitHub Zenodo
"slow Moore" k-Nim winner at most 3k+2 total odd even piles remoteness upper bound 2026 proof
"slow k-Nim" "3k" positions losing pile sizes parity tokens arxiv github unsolved counterexample
"Moore’s k-Nim" remoteness slow "piles" "number of tokens" solution closed expression discussion 2026
"slow k-nim" two tokens per pile "remoteness" number of piles shorter game proof 3k+2 latest 2026
```
