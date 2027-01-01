# Status of Problem 58

**[Follow-up on prior work](../../docs/counter-games-priority.md#46-parallel-lines).** The one-move losing set is Lemma 18 of the source paper. [Two earlier translations also yield a negative answer](RELATED.md) by a further argument.

Checked 31 December 2026 in Denver.

**Question.** In finite two-dimensional vector subtraction under normal play, does eventual periodicity on each rational line force both periods and starting coordinates to be uniformly bounded over all the lines?

**Source.** [Larsson, Saha and Yokoo, *Subtraction games in more than one dimension*, v4, page 30](https://arxiv.org/pdf/2307.12458v4#page=30) gives Definition 56 and states Problem 58. The [preprint](https://arxiv.org/abs/2307.12458) is a public source (level 3), with a [journal version in Theoretical Computer Science](https://www.sciencedirect.com/science/article/pii/S030439752400392X) (level 5). Numbering here refers to the preprint. The rules allow a singleton move set. The proof includes a noncollinear three-move example as well.

**Search outcome.** We found no earlier explicit answer to Problem 58 or unresolved objection. In the follow-up we found that [Chakrawar's November 2026 result](https://hexagonmath.org/2611.01142v1) implies a negative answer with an additional argument. Its two translated regions are stated in public Lean code (level 3). See [the derivation and its verification scope](RELATED.md). We make no priority claim.

**Scope.** The [proof](PROOF.md) answers Problem 58 under the uniform reading of Definition 56. It avoids relying on unbounded slope denominators by proving an exact delay for one fixed slope, even with unbounded periods. If bounds could depend on the intercept as well as the slope, this example would have such bounds. Conjecture 57 asks for failure of eventual periodicity itself and is not settled here. The extra moves and exact onset formulas are our extensions.

The local status collections returned no match for “Larsson”, “eventual periodicity” or “subtraction game”. Searches included these queries.

```text
"Problem 58" "strongly eventually periodic" subtraction games two-dimensional Larsson Saha Yokoo StackExchange conjecture solution
"2-d eventually periodic" rulesets "strongly" problem 58 resolved counterexample preperiod rational denominators vector subtraction games 2026
"Problem 58" "Larsson" "subtraction games" counterexample GitHub arxiv proof solved conjecture 2026
"eventual periodicity" "Yokoo" "subtraction games" games in more than one dimension 2026 ruleset period theorem preperiod regularity conjecture discussion
"Subtraction games in more than one dimension" "strongly" definition finite subtraction games geometric counterexample 2026 GitHub Lean proof
"subtraction games" "strongly eventually periodic" "Larsson" solution Problem 58 2025 2026 counterexample
"subtraction games" "eventual periodicity" Larsson Saha Yokoo 2026 Turing complete two dimensional outcome conjecture 57 58 solved proof arxiv
"Subtraction games in more than one dimension" max-symmetric 53 Problem 2026 preprint answer conjecture three moves Larsson additive bound
"Conjecture 50" "subtraction" "outcome" games Saha Larsson 2026 moves unbounded solutions replies 2D
```
