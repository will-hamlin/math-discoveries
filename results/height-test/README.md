# The 121-board trap

Take 1 to 9 counters of **each** color, the same number of both. Alternatively take exactly 10 red and 9 blue. You lose if you can't move.

Does swapping red and blue change the winner? Every one of the 121 boards with at most ten of each color says no. Try **10 red and 11 blue**, then **11 red and 10 blue**.

[Puzzle](puzzle.png) · [Answer](answer.png) · [The 121 checks](grid.png) · [Theorem](theorem.png) · [Four cards](note.pdf) · [Post text](POST.md)

<details>
<summary>Reveal the trick</summary>

With 10 red and 11 blue, take 10 red and 9 blue. No red remains. You win.

At 11 red and 10 blue the same move leaves one pair. Any equal removal leaves one to nine blues and one extra red. Either way the opponent takes all remaining blues with matching reds, ending the game.

Inside the smaller square any board with both colors present wins. Empty the smaller pile using equal removals, except at (10,10) where the special move works. The 21 boards with a missing color lose.

</details>

## How much evidence suffices?

Here is a specific prediction for subtraction games. **The player to move loses exactly when the smallest pile is a multiple of d.** A move subtracts a vector from a fixed list, with no negative pile allowed. Assume no move takes more than C from any pile.

**Theorem.** It suffices to check every board with each pile at most C+1. If these winners agree, the prediction holds everywhere. Even the exact Sprague-Grundy value is forced. It is the remainder of the smallest pile on division by d. The result also works with a different unit size for every pile.

For the puzzle take C = 10 and d = 11. All 121 tests through ten pass. One more row and column reveal the error. The [proof](PROOF.md) establishes sharpness for every C ≥ 2. The theorem certifies this particular divisibility test. It makes no general claim about how far to test for color symmetry. The questions are posed here. See the [search notes](STATUS.md).

## Check it

From this directory run

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The independent verifier checks 6,144 proposed tests on 1,152 rulesets, all 194 passes on 38,971 larger-box positions, and 39 instances of the sharp family. The [Lean audit](lean/HeightAudit.lean) uses Lean 4.33.1 and Std. The replay pins the proof files, rebuilds them in a temporary directory, runs leanchecker, audits axioms and requires rejection of the swapped example.

Will Hamlin with OpenAI Codex · 31 December 2026
