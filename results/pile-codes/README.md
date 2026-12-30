# One coin, nine ways

[Play offline](play.html) · [Puzzle](puzzle.png) · [Answer](answer.png) · [Pattern](pattern.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Post text](POST.md)

Nine piles hold one counter each. The others hold 10, 20 and 40.
A separate bank holds seven coins. Take one counter from each pile
in any nonempty selection, or take any positive number of coins.
Last move wins.

**Exactly one move wins. Which one? What if the bank has eight coins?**

![Nine singletons A through I and three piles of sizes 10, 20 and 40. There are seven bank coins. Find the winning move.](puzzle.png)

<details>
<summary>Show both answers</summary>

At seven, take all the singles and one counter from 10. At eight, leave
any single, take the other eight and take one each from 10 and 40.

![The seven-coin answer marks A to I and 10. At eight, the example leaves E and marks the other singles plus piles 10 and 40.](answer.png)

At sixteen, leave two singles. The number of wins is 36. At 39, there
are 126. The [whole distribution](pattern.png) is a row of Pascal's
triangle with each coefficient repeated eight times, except for the
empty selection at the end.

</details>

## The theorems

* Start with any number of one-counter piles. Each added pile holds
  one more than the entire previous total. For every bank smaller than
  the final total, divide the bank size by two once per added pile
  and round down. Choose that many singles to leave. Each choice
  extends to exactly one winning move. At the total, go second.
  Above it, reduce the bank to the total.
* With arbitrary base piles, each new pile larger than the earlier
  total duplicates every entry of the distribution of scores among
  selections, including the empty selection. For a bank one below a
  power of two, the [parity shortcut](PROOF.md#6-the-parity-shortcut-and-the-maximum)
  can identify the winning selection directly.
* If a position has one odd pile and total h, adjoining a pile of h−1
  makes the score exactly one. This fixes the order of the next pair
  and gives a maximum-value criterion on weakly superincreasing lists.

These are our questions about slow Moore Nim, played with an independent
Nim heap. See [prior work](STATUS.md) for the earlier zero test and
the existing long-chain lemma. We have no general necessity proof for
the maximum outside the size conditions.

## Reproduce

All commands run in this directory. The Python scripts use the standard
library in Python 3.10 or newer. Lean 4.33.1 and Std suffice for the
formal proof. The 16,800-cell check and its replay can take several minutes.

```text
python -B puzzle.py 7
python -B puzzle.py 8 --all
python -B puzzle.py 39 --count 9 3
python -B verify.py --full
node check-play.cjs
python -B replay.py --recheck --negative
```

[The independent enumeration](verify.py) compares literal minimax,
the computed values, the Pascal counts and the 4,095 labeled selections.
[The generator](generate.py) checks the certificate digits by default.
With `--write` it regenerates just those data. [The offline game](play.html)
uses no external services. [The Node test](check-play.cjs) runs the
logic with simulated controls, checks all 94,710 positions and plays
ten games to completion.

[The Lean audit](lean/Audit.lean) covers all the general score and
counting theorems, both sets of winning actions and the finite value
certificate. The negative test adds pile 20 to the seven-coin answer
and requires rejection. Lists in the proof store the last added pile
first. This is a bookkeeping convention, with separate positions for
every labeled singleton.
