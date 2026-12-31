# Take one from three

[Puzzle](puzzle.png) · [Four cards](note.pdf) · [Play offline](play.html) · [Post text](POST.md) · [Proof](PROOF.md) · [Sources and search](STATUS.md)

**Six piles hold 1, 8, 8, 10, 10 and 13 counters.** Each turn, take one counter from each of three different nonempty piles. Whoever makes the last legal move wins. Of the 20 possible opening choices, only two win. Which two?

[![Six labelled piles of 1, 8, 8, 10, 10 and 13 counters. Find the two winning openings.](puzzle.png)](note.pdf)

<details>
<summary>Show the answer</summary>

Take from both tens and either eight. Both choices leave 1, 7, 8, 9, 9 and 13 after sorting. That's the only losing reply position you can give your opponent.

The same two choices win if you start by adding two counters to each of the largest three piles, any number of times. If you go one step backwards to 1, 8, 8, 8, 8, 11, the player to move loses. This is the smallest all-positive example of a change in winner, unique up to reordering.

[Answer card](answer.png) · [The twist](twist.png) · [The general rule](theorem.png)

</details>

To play, download [the single HTML file](https://raw.githubusercontent.com/will-hamlin/math-discoveries/main/results/six-piles/play.html) and open it in a browser. The game solves positions directly on your device. It needs no network connection.

## The conjecture

The [last paragraph of Section 2, page 7](https://math.colgate.edu/~integers/vg4/vg4.pdf#page=7) of *More About Exact Slow k-Nim* by Chikin, Gurvich, Knop, Paterson and Vyalyi asks whether adding two to each of the three largest piles always preserves the winner if the total leaves 0 or 1 upon division by three.

**Yes, for both remainders.** We give a [formula](PROOF.md#the-winner-without-search) for every such position. The gap between the third and fourth piles enters that formula only through its parity. Increasing the largest three by two changes that gap by two and keeps every other gap fixed.

The paper already exhibits a failure at remainder two. We prove that their (0, 7, 7, 7, 7, 10) is the first possible example. Adding one to all piles gives the positive version in the puzzle. We do not assert a general outcome formula for the whole of remainder two.

## Every addition that works

Sort the piles from smallest to largest. Choose a fixed nondecreasing vector of nonnegative additions in the same order. It must preserve the winner on **every** board of the chosen input remainder. The output may have a different remainder.

The three basic additions are (1,1,1,1,1,1), (0,0,2,2,4,4) and (0,0,0,2,2,2).

| Starting total modulo three | Complete list |
| --- | --- |
| 0 | Add the basic vectors as many times as you like, in any combination. |
| 1 | Do the same. You may also add two to the largest pile alone once. |
| 2 | Add the same amount to all six piles. |
| Any total | Add the same amount to all six piles. |

The [proof](PROOF.md#why-the-list-is-complete) uses a very large last pile to force the first four gaps of a candidate addition, then four tiny tests to force the last gap. This classification is an extension of the published question. The results concern the winner under last-move-wins play.

## Verification

The [formal statement](lean/Goal.lean) defines the game recursively before any proposed formula appears. The [winner theorem](lean/Answer.lean) proves the conjecture. [AllInputs](lean/AllInputs.lean) proves the full [classification](lean/Inputs.lean). [Minimal](lean/Minimal.lean) proves uniqueness through the first total and on a larger unbounded region. [Puzzle](lean/Puzzle.lean) proves the opening result for all sizes in the family.

From this directory, run

```sh
python -B verify.py
node check-play.cjs
python -B replay.py --recheck --negative
```

* The standard-library Python verifier reconstructs the extra lookup, checks 35,949 local identities and compares the formulas against direct play on 53,725 sorted boards. It also checks all 13,989 reduced boards of total at most 38.
* The optional Node test exercises all 80 opening choices on the four interactive boards, the hints and the turn controls.
* The proof needs Lean 4.33.1 with Std. The replay checks the three pinned statement files, compiles source copies in a fresh directory, audits [the axioms](lean/Audit.lean), runs `leanchecker` and checks rejection of an incorrect opening. Allow several minutes. No solver or external mathematical library is imported.

Will Hamlin with OpenAI Codex · 31 December 2026. [Prior work and limits](STATUS.md).
