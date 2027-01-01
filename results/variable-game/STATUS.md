# Source and scope

Bołdyriew et al., [Extending Zeckendorf's Theorem to a Non-constant Recurrence and the Zeckendorf Game on this Non-constant Recurrence Relation](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=6), The Fibonacci Quarterly 58 (2020), no. 5. The [last two questions of §7](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=20) ask for an unrestricted upper bound and further recurrences to which the game extends.

The paper already bounds the length by the initial minus final coin count and gives the minimum via combining trees. Here we compute the exact maximum, determine every attainable length from units, and give sharp worst-case loss from the initial count. The extension uses the classical Ostrowski type of two-term recurrence with arbitrary positive partial quotients. Our game uses the difference of consecutive combines as the split vector. Section 1 of the proof gives a termination argument even when the coin count grows.

The exchange proof and Lean files adapt the [fixed-coefficient](../zeckendorf/PROOF.md) and [shortest-game](../tribonacci/PROOF.md) arguments. A full upper box now needs just one coin in the box below it to combine, so the exchange, the termination weight and the scan require separate arguments. In the Lean and Python files the parameter at index zero is $b_1$ and the first box is numbered zero.

Searches on 31 December 2026 Mountain time included the paper and preprint titles, generalized and nonconstant games, maximal length, unrestricted bounds, and Ostrowski game variants. No matching solution to these questions was located. Priority is unconfirmed. OpenAI Codex assisted with research, proofs, formalization, testing and exposition. There has been no independent human review.
