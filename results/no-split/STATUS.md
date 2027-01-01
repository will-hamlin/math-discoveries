# Sources and scope

Elżbieta Bołdyriew et al., [Extending Zeckendorf's Theorem to a Non-constant Recurrence and the Zeckendorf Game on this Non-constant Recurrence Relation](https://arxiv.org/abs/2009.12475), The Fibonacci Quarterly 58, no. 5 (2020). The published [Conjecture 6.7, p. 73](https://par.nsf.gov/servlets/purl/10318394#page=19) refers to the priority order of Theorem 6.4. The preprint labels the corresponding items [Conjecture 7.7](https://arxiv.org/pdf/2009.12475#page=18) and [Theorem 7.4](https://arxiv.org/pdf/2009.12475#page=15). See [Definition 6.1](https://arxiv.org/pdf/2009.12475#page=6) for the moves.

The strategy and combine-count recurrence come from the paper. The argument here proves the conjectured guarantee through the end of the game. The winner statement applies to starts at terms of the sequence. Either player can force the specified length, and exactly one seat benefits from its parity.

The formalization tracks a strategy tree up to the first possible split. At an opponent node the split conditions are false and every legal combine has a subtree. At a defender node a legal priority combine exists and is unique. Leaves forbid both types of move. This is why the split output vectors are needed only in the independent minimax check.

Searches on 31 December 2026 Mountain time included both paper titles, the preprint number, conjecture numbers, nonconstant recurrence games, forcing no splits, and the two-player strategy. No matching prior proof was located. Priority is unconfirmed. OpenAI Codex assisted with research, proofs, formalization, testing and exposition. There has been no independent human review.
