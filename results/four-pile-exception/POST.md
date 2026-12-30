# It worked until 173

## Post

Four piles. 15 possible choices. Each choice wins for a different number of bank coins, from 0 to 14.

I thought that meant the biggest pile had to outweigh the other three.

It worked through 172 counters. Then 15, 38, 56, 64 broke it.

Which piles win with 7 coins?

## How to play

On your turn, take one counter from each pile you choose, at least one pile. Or take any positive number of coins from the bank. Last move wins. You know the bank size before you choose.

## Answer

Take one from 56 and one from 64. Leave the bank alone. The piles are now 15, 38, 55 and 63. Their combined game value is seven. Your opponent has to break the tie, and you can keep restoring it.

## Why it surprised me

Two independent programs checked every sorted four-pile board through 239 counters, including empty piles. Out of 6,202,690 boards, 134,627 achieved all 15 scores. Only two of those broke the size rule. Lean verified both examples.

## The second exception

I also thought exactly one pile had to be odd. That worked through 238. Then 23, 56, 67, 93 did it with three odd piles. This time, with seven bank coins, take one from 67 alone.

## Alt text

* **Puzzle.** Four piles A, B, C, D contain 15, 38, 56 and 64 counters. Seven bank coins sit below them. Take one from each chosen pile or take any positive number of coins. The last move wins. The largest pile is smaller than the other three together.
* **Answer.** Take one from C and D with seven bank coins. For bank sizes 0 through 14 in order, take one from each letter in A, ABD, D, BC, AD, BCD, ABCD, CD, AC, ACD, C, BD, ABC, AB, B. The largest pile holds 64. The others total 109.
* **Proof.** All 1,722,495 sorted boards through 172 counters passed the test. Among 39,150 boards with 173 counters, just one broke it. A position scores the smallest whole number missing among its replies. After you match the bank, your opponent must break the tie.
* **Second board.** With piles A to D of sizes 23, 56, 67, 93, the choices for banks 0 through 14 are ACD, A, AB, ABC, CD, ABD, BCD, C, BC, BD, AC, B, ABCD, AD, D.

## Scope

The guesses are our own. This is a counterexample to a proposed generalization of our earlier results. We make no claim of priority or of settling a published conjecture. Will Hamlin with OpenAI Codex. [Game definition and prior results](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7).
