# How long can you hold out?

Take one counter from one or two different nonempty piles on each turn. You lose if you cannot move. The winner plays as quickly as possible. The losing player tries to last as long as possible.

**On six nonempty piles, exactly one family of losing boards attains the lower bound without rounding.** Four piles have one counter, one has two and the last has any odd number at least three. A board with 1, 1, 1, 1, 2, 11 lasts exactly 14 turns under optimal play.

[Puzzle](puzzle.png) · [Answer](answer.png) · [Strategy](strategy.png) · [General result](theorem.png) · [PDF](note.pdf) · [Post text](POST.md)

## Results

Let $S$ be the total and $f$ the largest pile. The [published lower bound](https://arxiv.org/pdf/2611.27343#page=3) for the length is $\lfloor(S+f)/2\rfloor$. We give an arithmetic test for equality, including zeros. Check five simple families and at most 21 first moves. The test also gives all optimal openings for winning boards at the bound.

This decides when the exact seven-pile game, where every move must use two piles, already attains the six-pile length at the smallest possible size of pile seven. We also prove that a universal addition preserving the winner changes optimal length by an amount independent of the starting size of the largest pile. If all piles start at three or more, the change must equal half the number of counters added.

These results address parts of [Sánchez Galán and Xu, Section 9](https://arxiv.org/pdf/2611.27343#page=17). We do not evaluate all six-pile lengths or settle the unrestricted shift problem.

[Proof and reply tables](PROOF.md) · [Shift theorem](SHIFTS.md) · [Status check](STATUS.md) · [Statement](lean/Question.lean) · [Lean audit](lean/Audit.lean)

## Reproduce

From this directory run

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The independent Python verifier calculates lengths directly from legal moves. It checks 38,760 six-pile boards, including 4,945 replies from the proof, and 31,824 seven-pile boards. No third-party Python libraries are needed.

The formal replay needs Lean 4.33.1 and Std. It copies five shared modules from the [preceding result](../seven-piles/lean/Goal.lean) and the remaining modules from this directory into a fresh temporary folder, checks statement digests, builds, rechecks with leanchecker, audits the axioms and requires rejection of a false game length. Use `--bin` if the pinned toolchain is outside the usual locations.

Will Hamlin with OpenAI Codex · 31 December 2026
