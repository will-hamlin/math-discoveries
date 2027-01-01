# Status of the nested-limit questions

**[Follow-up on prior work](../../docs/counter-games-priority.md#49-nested-limits).** The review distinguishes nested quotas from the distinct-pile rule of slow Nim.

Checked on 31 December 2026 in Denver.

**Questions posed here.** For any number of colors, fix strictly increasing positive integer bounds on the numbers removed from successive prefixes of the colors. Can one predict the winner, a winning move and the length of every play with no missed wins? Which additions preserve the outcome on every board? Does that symmetry survive an independent pile with free choice of the amount removed?

**Search outcome.** We found no matching formula, proof of the general statements, previously published version of the counterexample, competing claim or unresolved objection in the results reviewed. These are questions from this investigation. We make no priority claim.

**Related work.** [Larsson, Saha and Yokoo](https://arxiv.org/abs/2307.12458) (public preprint, level 3, also [journal article](https://www.sciencedirect.com/science/article/pii/S030439752400392X), level 5) study finite vector subtraction games. For fixed limits the color moves here form such a set. The [slow k-Nim paper, Theorem 2](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=8) (refereed, level 5) considers taking one from each of several distinct heaps. The [work on remoteness in exact slow Nim](https://math.colgate.edu/~integers/yg1/yg1.pdf) (level 5) treats taking exactly a specified number of such single tokens. Here the prefix limits allow multiple removals per color and the total may vary.

**Scope.** The [general theorem](PROOF.md) assumes integer stocks, normal play, positive quota increments and a fixed color order. The independent pile is a separate variant. Its counterexample uses three colors and permits taking from exactly one component on a turn. The limit on the plain pile in the finite certificate is sufficient because play never increases it.

The local collections had no matching entries for “slow Moore”, “subtraction game”, “nested subtraction” or “multidimensional subtraction games”. Matches on “polymatroid” were unrelated. Searches included

```text
two-dimensional subtraction game up to k tokens at most one red chip two piles winning strategy Smith remoteness k+1
two pile subtraction game take at most k tokens with at most one from second heap P positions k coloured tokens proof
"at most one" "tokens" subtraction games two heaps k stones "red" Nim k-nim winning strategies bounded moves
"subtraction games" "remoteness" two heaps triangular moves arxiv normal play Smith 2026 solutions counterexamples Github
generalized two color red blue stone subtraction game at most k total at most c red take away game strategy limited number of red stones
"at most" "red counters" "blue counters" subtraction game two colour take away maximum amount of each P-position 2D maximum weighted sum
"multidimensional subtraction games" "remoteness" two piles triangular move set max linear function lattice P positions exact formula 2026
"subtraction games" two dimensional "trapezoid" moves simplex bounded sums P-positions arithmetic strategy 2026 Fraenkel
"subtraction games" "polymatroid" move set nested constraints take-away games remoteness strategy impartial maximum linear forms
"subtraction game" "nested" "heaps" simultaneous removal bounds cumulative sums remoteness multi-dimensional impartial game
"subtraction games" "partitions" multidimensional "P-positions" Ferrers Young diagram bounds rook Wythoff nested subtraction
combinatorial games subtraction stone piles cumulative limits suffix sums red blue green "at most" nested limits impartial token game solve arxiv counterexample
"multidimensional subtraction games" "remoteness" monotone subtraction cones polytope Nim latest preprint 2026 github zenodo comments
"remoteness" "take-away" Moore Nim restricted k piles vector subtraction games capacity proof general theorem
"invariant" "Sprague-Grundy" shifts P-position two heaps colored counters k "Slow Nim" nested move addition simultaneous legal subtraction games
"shift" "P-position" "Grundy" nested limits multidimensional subtraction games simultaneous compound bounded Nim move k all colors 2026
"remoteness" "Sprague-Grundy" nested impartial games subtraction P shifts selective compound counterexamples translation 2026 proof discussion arxiv
```
