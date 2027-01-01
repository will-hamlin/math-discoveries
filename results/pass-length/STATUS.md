# Status of the large-pile questions

**[Follow-up on prior work](../../docs/counter-games-priority.md#37-a-large-pile).** Corollary 8.6 of Sánchez Galán and Xu already implies the length of the million-turn puzzle. The general threshold allows arbitrary sizes outside the largest pile.

Checked on 31 December 2026 in Denver.

1. For any number of piles in slow Moore Nim, remove one token from each of one or two nonempty piles. Write M for the total outside a designated pile of size n. Is D(n+2)=D(n)+2 for optimal normal-play length whenever n is sufficiently large in terms of M? Does n at least M minus three suffice when the designated pile is largest? **Partial results for small dimensions and special families.** These questions extend the six-pile calculation in [the preceding work](../seven-piles/PROOF.md) from outcomes to lengths and to arbitrary dimension. Theorem 3.1 and Section 9 of [Sánchez Galán and Xu](https://arxiv.org/pdf/2611.27343#page=17) (public proof, level 3) relate exact slow 2-Nim to the Moore game in one lower dimension and ask for the six-pile Moore length. [Gurvich and Naumova](https://arxiv.org/abs/2612.11129) (level 3) study exact slow Nim with two-pile moves on at most six piles. Corollary 8.6 of Sánchez Galán and Xu also [covers one arbitrary pile alongside any number of singletons](../../docs/counter-games-priority.md#37-a-large-pile). Neither paper gives the proposed dimension-free threshold. The [Slow A-Nim paper by Heubach and Dufour](https://www.researchgate.net/publication/404144808_On_the_mathcalP-positions_of_some_infinite_families_of_Slow_A-Nim) studies outcomes for other move sets, including the two extreme choices of one or all piles. [Gurvich and Naumova](https://arxiv.org/abs/2612.25516) address game classes related to normal and misère values.
2. More generally, take an acyclic game graph, a counter of size n, and allow a turn to decrease just the counter, take an edge, or take an edge and decrease the counter. Every edge can be played without using a counter. A specified subset can also be played while using a counter. Is there a uniform period-two law for the winner and optimal length in terms of the maximum path length? What is the sharp universal threshold? **No solution found.** This is our own generalization. We found no matching preprint, formal proof, open objection or competing claim in the results inspected. A game where each player has a private pass uses different rules.

3. If up to k piles may be used for any fixed positive k, is there a period-two threshold in terms of M independent of the number of piles? **No matching general length bound found.** The [2020 Slow k-Nim paper](https://math.colgate.edu/~integers/ug3/ug3.pdf) (refereed, level 5) studies these rules, with formulas in particular parameter ranges and counterexamples to parity tests. Exact slow Nim requires exactly k piles. The general arena question above allows arbitrary choices of which moves can combine with spending one counter.

The local status collections gave no matches for “slow Moore Nim” or “remoteness”. We checked the relevant paper statements and searched across articles, discussion and proof archives. This is a status check, with no claim to historical priority.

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
```
