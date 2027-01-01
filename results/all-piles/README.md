# Cross out 80 moves

On each turn take **1 to 10 reds and 1 to 9 blues**. You must take some of each. If you can't move, you lose.

There are 90 possible move types. Can you erase 80 of them for both players, once and for all, without changing the winner on **any** starting board? Can you erase 81?

[Puzzle](puzzle.png) · [Answer](answer.png) · [Strategy](strategy.png) · [Lower bound](proof.png) · [All four cards](note.pdf) · [Post text](POST.md)

<details>
<summary>Reveal one solution</summary>

Keep the nine equal moves (1,1) through (9,9), and one extra move (10,9). These are exactly the moves from the [121-board puzzle](../height-test/). You can even restore any subset of the other 80 moves. The winner stays the same.

On paper remove as many whole groups of 11 reds and 10 blues as possible. A board is losing exactly when one of the two remainders is zero.

* If both remainders are positive, look at the ones that fit their color's limit. There is at least one. Pick the smallest that fits. Take that amount of each color, stopping at nine for blue. This makes a remainder zero.
* If either remainder is zero, every legal move has to break into a whole group. A move takes strictly less than a group of either color, so the new remainders are both positive.

For example, with 24 red and 37 blue the remainders are 2 and 17. Take two of each. The new remainders are 0 and 15.

**Ten moves are necessary.** Start with ten blue and any number of reds from 1 to 10. All ten boards win in the full game. The winning move must empty the reds. Leaving even one would leave a winning board for the other player, since both remaining counts would fit their limits. Therefore a list that works everywhere must offer all ten red amounts.

</details>

## How many solutions?

**Exactly 45.** Put the ten moves in order of red amount. Pick any two rows to share a blue amount. Give the other eight rows their own amounts. Number these nine groups in order of first appearance, starting at one. This gives every optimal list once.

[All 45 solutions as a CSV](45-move-lists.csv). Each row gives the blue amount for each of the ten possible red amounts.

For the full game, [Smith's minimum rule](../../docs/counter-games-priority.md#54-minimum-move-lists) already determines the winner. Crossing out moves can tie the two choices together. The [full proof](PROOF.md) gives a formula for the winner and the Sprague-Grundy value for any number of piles with different limits. It also characterizes **every** minimum list preserving all winners and counts the lists by set partitions. The [status note](STATUS.md) describes the scope.

## Check it

Run from this directory with the sibling height-test result present.

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The [independent verifier](verify.py) compares the full and reduced games on 46,871 boards for 56 cap lists. It tests 46,491 moves to smaller labels and 349 necessary amounts, exhausts 604 small candidate lists and checks all 45 solutions to the puzzle. The [Lean audit](lean/AllAudit.lean) includes the formula, lower bound on required amounts and the characterization by order of first appearances. The conversion from the characterization to a product of partition counts is given in the written proof. The replay pins sources, rebuilds in a fresh directory with Lean 4.33.1 and Std, runs leanchecker, audits axioms and requires a deliberately invalid cap to fail.

Will Hamlin with OpenAI Codex · 31 December 2026
