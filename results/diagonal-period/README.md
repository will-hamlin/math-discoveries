# The last false start

A negative answer to **[Problem 58](https://arxiv.org/pdf/2307.12458v4#page=30)** in Urban Larsson, Indrajit Saha and Makoto Yokoo, *Subtraction games in more than one dimension*, preprint v4. We use their Definition 56. See the [status and scope note](STATUS.md).

## A puzzle you can play on paper

Start with x red counters and x + 1,000,000 blue counters. Each turn take one red and two blue. If you can't, you lose. Write down the first player's result for each x starting at 0.

**Where does a block first start repeating forever?** You can pick a block of any positive length.

[Puzzle card](puzzle.png) · [Answer](answer.png) · [Why no earlier start works](proof.png) · [The paper](theorem.png) · [Four-page PDF](note.pdf) · [Post text](POST.md)

<details>
<summary>Reveal the answer</summary>

**At x = 999,999.** The shortest repeating block from there is W L L W.

Try eight extra blues first. The bar marks the earliest start.

```
x        0 1 2 3 4 5 6 | 7 8 9 10 11 12 13 14 15
winner   L W L W L W L | W L L  W  W  L  L  W  W
```

The number of turns is the smaller of x and half the blue count rounded down. Red runs out first until the counts reach the ratio 1 to 2. From there, every other extra blue buys another turn.

With a million extra blues, the losses from x = 1,000,000 occur in pairs, four places apart. Any period must carry the start of one pair to the start of another. So it must be a multiple of four. At 999,998 the first player loses. At every positive multiple of four steps later they win. That's the last mismatch. The win at 999,999 already fits.

</details>

## Why this answers the question

The paper asks whether eventual repetition on every line of positive rational slope forces a common bound on when repetition starts and how long the periods are.

One subtraction vector, **(1, 2)**, suffices. On any such line, the limiting color eventually stays the same. A step along the line that adds an even number of reds and a multiple of four blues then preserves the winner. But with m extra blues the first possible starting index is exactly **max(0, m − 1)**. Even if we fix the slope at one and allow arbitrarily long periods, the start is unbounded.

The [full proof](PROOF.md) covers extra moves and gives **all** valid starts and periods on every diagonal with m ≥ 0. One example allows (1, 2), (1, 3) and (2, 4). The distinction remains if we count successive lattice points on a line. [Conjecture 57](https://arxiv.org/pdf/2307.12458v4#page=30) asks a different question.

The original paper's Lemma 18 gives the one-move losing set. [An earlier three-move theorem also implies a negative answer](RELATED.md). Our example gives the exact start by counting turns.

## Check it

From this directory, run

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The first command solves 1,016,073 positions in 29 rulesets directly. It checks 12,673 rational lines, 2,117 diagonals and 50,808 candidate periods. The second rebuilds the [Lean proofs](lean/Audit.lean) with Lean 4.33.1 and Std in a temporary directory, replays their declarations with leanchecker, audits axioms and checks rejection of an earlier start. The proof covers the infinite claims.

Will Hamlin with OpenAI Codex · 31 December 2026
