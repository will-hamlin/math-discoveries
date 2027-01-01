# You know the period. Where does it start?

Imagine a game with three piles. One pile starts with three counters. You choose the size $m$ of the second. I choose the size $n$ of the third so that **whoever plays first loses**. On a turn, remove any positive number from one pile. The last player to move wins.

In ordinary Nim, there is exactly one right answer for me at each $m$. If you pick $0,1,2,3,4,5,6,7,\ldots$, I pick $3,2,1,0,7,6,5,4,\ldots$. The difference $n-m$ repeats every four entries.

Now allow a single extra rule. There may be a positive multiple of four $M$ such that whenever the third pile has at most $M$ counters, any excess above $M$ on the second pile disappears. Apply this at setup and after each move. You get a program that answers a yes-or-no question for any $i,n$. Would the rule remove counter number $i$ from the second pile if the third pile had size $n$? Every call finishes. The program need never tell you whether a cutoff exists.

Here is what happens with $M=8$.

```text
your size m      0   1   2   3     4   5   6   7     8   9  10  11    12  13  14  15
my size n        3   2   1   0     7   6   5   4    11  12   9  10    15  16  13  14
difference      +3  +1  −1  −3    +3  +1  −1  −3    +3  +3  −1  −1    +3  +3  −1  −1
```

**The shortest eventual period is always four. No algorithm can always give even an upper bound on where the repeating tail starts.** This holds in an explicit family where both the comparison rule and the answer at any one index are primitive recursive. There is no procedure that always confirms a correct claim that period four works from the beginning and never confirms a false one, even if it may run forever on false claims.

The reason is that the second pattern can start at four times the first successful stage of a bounded simulation. If the simulated program never finishes, the first pattern continues forever. A reliable bound on where to stop looking would solve the halting problem.

## Why this is a question about games

[Steven Byrnes's 2003 paper](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=13) proposes a search for a finite description of all future answers. In the periodic case that includes a starting index and a period. Our construction shows why the input format matters. It works for **losing positions**, using two infinite chains and a fixed three-element chain. Without the extra pile it works for Grundy value three.

Every one of these games really does repeat. If the cutoff, or its absence, is explicitly given, the answer is immediate. The impossibility concerns a single algorithm taking a comparison program as input. The [explicit bounds for three-row Chomp](../chomp-periods/) use its particular geometry and are unaffected.

## Read and check

* [Proof](PROOF.md) gives the moves, the two four-term patterns and the reduction.
* [Scope and sources](STATUS.md) clarifies the input assumptions and discusses earlier work.
* [Short post](POST.md) gives the puzzle and reveal.
* [Lean statements](lean/Audit.lean) include the direct losing-position version and the computability results. [Replay script](replay.py) checks the proofs and rejects a start one step too early.
* The [Python check](verify.py) constructs the finite orders from their edges. It checks 22,932 index pairs across nine orders, including direct win/loss play with the extra pile.

[When a search does work](FORMULAS.md) gives a sufficient condition on the input language. In particular, if the comparisons are supplied as formulas using addition and order on the natural numbers, a uniform search terminates.

From the repository root, run `python -B results/two-chains/verify.py` for the finite check. With the [Lean setup](../../docs/verification.md), run `python -B verify.py --two-chains` for the full check.
