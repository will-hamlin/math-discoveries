# The 2,027-counter game

A puzzle for New Year's Eve. There are 1,002 red and 1,025 blue counters. Take 1 to 4 counters in total on your turn, including at most two red. Whoever takes the last counter wins.

**There are eleven ways to start. Only one wins. Which one?** If four reds are repainted blue before the game, what changes?

[Puzzle](puzzle.png) · [Answer](answer.png) · [Strategy](strategy.png) · [Twist](twist.png) · [Four-page PDF](note.pdf) · [Post text](POST.md)

<details>
<summary>Reveal the move and an elementary proof</summary>

Take two red and two blue. The first player wins in **895 turns** if neither player ever passes up an available win. After the repaint, the second player wins in **894 turns** on the same condition.

### Count to nine

Each red is worth three points and each blue one point. The initial score is 4,031. The opening takes eight points, leaving 4,023 = 9 × 447 and 1,000 reds.

Whenever you hand over **9n points with at least 2n reds**, the number of blues is a multiple of three. After your opponent moves, use the following table. Count the reds at the beginning of the pair of turns.

| Blues they take | What the two turns together must take |
| --- | --- |
| Zero, with more than 2n reds available | 3 red |
| Zero with exactly 2n reds, or 1 to 3 blues | 2 red and 3 blue |
| Four blues | 1 red and 6 blue |

Each row gives a legal reply. In the first row they took one or two reds. In the second row the blues are available, even if they took no blues, since exactly 2n reds leaves 3n blues. Your reply completes a group of five after they took one to four. In the third row there had to be at least six blues. The reply is one red and two blue.

All three rows remove nine points and leave at least 2(n − 1) reds. Keep going for 447 pairs of moves. You take the last counter.

### Why the opening is unique

Any other opening takes one through seven points. The opponent can make the two opening moves total eight points, since the missing one through seven points can always be made with at most two reds and two blues. There are still at least 998 reds, comfortably above 894. The opponent now owns the nine-point strategy.

Repainting four reds blue subtracts eight points before play. With 998 reds and 1,029 blues, the second player can start the same strategy immediately. The [general argument](PROOF.md) proves the length even when players choose other winning moves.

</details>

## The wider result

Suppose the colors are ordered and have strictly increasing positive integer limits. If the limits are 2, 3 and 7, then a move takes at most two reds, at most three reds and greens together, and at most seven counters altogether. Any nonempty removal within these limits is legal.

For **any number of colors** a short calculation predicts the winner, gives a winning move when one exists and gives the exact length of every play in which nobody misses a win. There is a complete classification of the additions that preserve every winner. For three colors, the symmetry can break if players can use a separate pile instead of making a color move.

* [General theorem and proof](PROOF.md) · [Background and scope](STATUS.md)
* [Lean statements and axiom audit](lean/Audit.lean) · [Independent checks and solver](verify.py)

## Check it

In this directory, with the repository's other results present, run

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The Python check uses direct move enumeration on 15,315 boards for 56 choices of limits. It compares the lengths against exact fractions, the integer recurrence and the constructive strategy. It also verifies the 1,050 entries of the three-color certificate and checks 3,080 additional boards with a separate pile. The Lean 4.33.1 proof uses Std and the existing game-length definitions in this repository. The replay checks the pinned statements, rebuilds from source in a fresh directory, runs leanchecker, audits axioms and makes sure that changing 895 to 896 fails.

Will Hamlin with OpenAI Codex · 31 December 2026
