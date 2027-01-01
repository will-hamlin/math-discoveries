# Status of the minimum-list questions

**[Follow-up on prior work](../../docs/counter-games-priority.md#54-minimum-move-lists).** Smith’s 1966 minimum rule yields the winner with the full list. The minimum list, its classification and the count require a further argument.

Checked 31 December 2026 in Denver.

**Questions posed here.** Take a positive amount from each pile, with a separate fixed upper limit per pile. What is the full nim-value? How few distinct move types preserve every winner, and what are all such minimum lists?

The full game is a conjunctive compound of bounded subtraction games under the convention that play ends when any pile is empty. The reduction and classification concern fixed subsets of the full product of legal amounts. We found no matching classification, competing claim or outstanding objection in the material reviewed. This is a limited search and we claim no priority, including for the full game's value.

[Fraenkel](https://math.colgate.edu/~integers/eg6/eg6.pdf) studies two-pile games with size-dependent simultaneous moves. [Boros, Gurvich, Kitrossky and Makino](https://math.colgate.edu/~integers/xg7/xg7.pdf) study compound games on hypergraphs. [Beideman, Bowen and Müyesser](https://math.colgate.edu/~integers/ug4/ug4.pdf) study selective compounds. These are refereed sources (level 5). The correspondence between [restricted growth strings](https://mathworld.wolfram.com/RestrictedGrowthString.html) and set partitions is standard, as is their [Stirling number count](https://mathworld.wolfram.com/StirlingNumberoftheSecondKind.html). The game-specific step is proving that the allowed columns are exactly those strings.

The local status collections had no match for “saturating Nim”, “subtraction games” or “restricted growth”. Searches included

```text
"subtraction games" "each pile" remove at least one at most k per pile simultaneous different upper limits Sprague-Grundy game winning strategy min two dimensional
"selective" "conjunctive" compound subtraction games "Sprague-Grundy" take from all piles limited amount bounded Nim same all k maximum different limits
"vector subtraction games" rectangular moves 1 to a 1 to b both piles "Grundy" maximum theorem 2026 proof github comment
"every heap" "at most" limited removal all heaps "nim" "conjunctive" min height shift cap pile solution nimbers games cross reference
"subtraction games" "restricted growth" partitions minimum moves preserving P-positions conjunctive Nim counting
"minimal" "conjunctive" subtraction games "Stirling" Grundy function reduction sets of moves same outcomes symmetry positions all heaps
restricted growth strings set partitions bijection Stirling second kind combinatorics mathworld
```
