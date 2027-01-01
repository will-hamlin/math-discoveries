# Same total, different winner

Take one counter from each of two different nonempty piles. Players alternate. The last move wins. You get to choose which row to play first.

![Which board would you take?](puzzle.png)

[Answer](answer.png) · [The trick](trick.png) · [Sharp bound](theorem.png) · [Four-page PDF](note.pdf) · [Post text](POST.md)

## What holds for every board in the family

With four threes every opening loses. With three ones and a nine the only winning openings take one from the nine and one from any of the ones. Replace 21 by **any odd number at least 21** and 43 by **any number at least 22 above it**. All the answers stay the same.

In the corresponding six-pile game a turn uses one or two piles. When the largest holds at least the sum of the other five minus three, adding two to it never changes the winner. The constant three is sharp. For an even sum of the five smaller piles we give a direct winning test and classify every sorted addition that preserves the winner when both boards lie in this range.

[Proof and classification](PROOF.md) · [Source and status checks](STATUS.md) · [Lean audit](lean/Audit.lean)

[Sánchez Galán and Xu, §4](https://arxiv.org/html/2611.27343v1) already gave two boards with the same ordered parities and opposite winners. Their totals differ. Here the totals agree throughout the family, and we determine all winning openings.

This is partial progress on the seven-pile problems in [Sánchez Galán and Xu, §9](https://arxiv.org/pdf/2611.27343#page=17). We prove restrictions on global shifts. The general remoteness question and the existence of any nonzero global shift are outside the conclusions of this result. The stronger zero-only proposition `Seven.Nonzero` in [Goal](lean/Goal.lean) is a research target and is **not** included in the audit.

## Verification

Run these commands from this directory.

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The first needs only standard Python. It checks all 1,024 local rules, recreates the game from the move definition and tests both seven-pile puzzles with all 21 labeled openings each. The second uses Lean 4.33.1 and Std. It checks the original goal file's digest, builds from source in a clean directory, replays the declarations with leanchecker, inspects the axiom reports and requires a false winning opening to fail. Use `--bin` to select a toolchain directory explicitly.

The definitions in [Goal](lean/Goal.lean) use sorted positions and permit zeros. [Large](lean/Large.lean) proves a stronger size range than the original even-subtotal statement. [Challenge](lean/Challenge.lean) proves the sharpness and the full puzzle. [Classify](lean/Classify.lean) handles all sorted additions in the even-subtotal range and gives the bound on global shifts.

Will Hamlin with OpenAI Codex · 31 December 2026
