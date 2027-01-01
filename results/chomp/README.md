# Can you make me lose?

I give you a chocolate bar with rows of **9, 8 and 6 squares**. You choose the last row, anywhere from 0 to 6 squares. I get the first bite. Can you give me a losing board?

[Puzzle](puzzle.png) · [Answer](answer.png) · [Keep reading in the PDF](note.pdf) · [Share](POST.md)

<img src="puzzle.png" width="460" alt="Rows of 9, 8 and 6 chocolate squares. Pick a fourth row of zero to six squares. The upper left square is poison.">

Bite a square, remove it and everything to its right in that row, and make the same cut in each row below. Eating the upper left square loses.

<details>
<summary>See the winning bite</summary>

I bite the first square of row three. The last two rows disappear. You face 9 and 8.

If you shorten the top row to $t$, I shorten the second to $t-1$. If you shorten the second to $t$, I shorten the top to $t+1$. I always hand back two rows one square apart, eventually just the poison.

</details>

## What this answers

[Arnav Garg, 2026, §8 question 1](https://arxiv.org/pdf/2604.25952v2#page=9) asks whether every valid first three rows can be completed to a losing four-row Chomp position once the width is large enough. **No.** For every $a\ge 3$, more than half of the pairs $a\ge b\ge c\ge0$ admit no such last row. The majority still fails if we restrict to $a>b>c>0$ and allow every $0\le d\le c$.

For example, at width 10 just 21 of 66 pairs work. The number in each green cell gives the only last row that works.

<img src="table.png" width="460" alt="A triangular table for width 10. Green cells give the 21 working fourth-row lengths, including zero. The other 45 cells have no losing completion.">

The short family uses the classical two-row strategy. The counting proof gives an all-width bound. The source already proves that a working fourth row is unique. This result settles the separate existence question from the preprint. It leaves the general problem of finding the winning opening on rectangular boards open.

[Full proof](PROOF.md) · [Lean statements](lean/Audit.lean) · [Exact period 96 in one slice](PERIOD.md) · [Prior work and scope](STATUS.md)

## Reproduce

From this directory, using Python 3.10 or later, run

```sh
python -B verify.py
python -B verify.py --catalogue
python -B replay.py --recheck --negative
```

The first check compares direct play with the recurrence on every board up to width 18 and verifies the period certificate. The optional catalogue check reconstructs 4,316,097 losing boards through width 500 and checks the author's counts, medians and family labels for all 301 overlapping widths. The Lean replay requires Lean 4.33.1 and its standard library. It checks the all-width extension results, rebuilds the proofs from source and runs a negative test. The period calculation has a separate proof and executable check.
