# The two ways to take seven

[Catalogue](../../CONTENTS.md) · [General solution](PROOF.md) · [Sources and scope](STATUS.md) · [Solver](solve.py) · [Lean](lean/Audit.lean)

Place three piles in a line and a fourth pile off to the side. Remove any positive number of stones from one pile, or shrink two neighboring piles on the line together. Empty piles keep their places. The player with no move loses.

| Left | Middle | Right | Separate |
| ---: | ---: | ---: | ---: |
| 24 | 1 | 540 | 558 |

**Exactly two moves win.** Take seven from the left or seven from the right. Add just one stone to the separate pile and there is no winning move.

The same puzzle works if you add $96t$ stones to each of the two large piles, for **any** integer $t\ge0$.

## Every position

This is [Kadam, Dufour and Heubach's Open Problem 3](https://arxiv.org/pdf/2604.02587v1#page=29). Denote a position by $(b,a,c,d)$ in the order shown in the table. Reflect the line to put the smaller end on the left.

For each bound $B$ on the left pile there is a **single finite table** that describes every losing position, even with the other three piles unbounded.

* If $a$ reaches the distance from $b$ to the next strictly larger power of two, the position loses exactly when $d=a+b+c$. For $b=0$ use distance zero.
* At the remaining middle sizes each row has a finite initial segment followed by diagonal rays. Each ray starts at a pair $(c_0,d_0)$ and contains $(c_0+tp,d_0+tp)$ for all $t\ge0$. The step $p$ and cutoff work for all the rows together.
* [The proof](PROOF.md) specifies the table, gives an explicit bound on its size and a matrix-power formula with no recursion on game positions. It also describes **every winning move**, including how to report a long interval of them without listing its members.

The size bound depends only on the smaller end. It grows quickly. The solver is useful when that end is small even if the other numbers have hundreds of digits. Large sizes at both ends can be expensive.

## Try it

Run these commands from the repository root.

```console
python -B results/nim-transfer/solve.py 24 1 540 558
python -B results/nim-transfer/solve.py 24 1 540 559
python -B results/nim-transfer/solve.py 24 1000000000 96000000540 96000000640
```

The last position has 999,999,949 winning destinations. The program returns 24 individual destinations and a single interval covering all the others.

## Check it

```console
python -B results/nim-transfer/verify.py
python -B results/nim-transfer/replay.py --recheck --negative
```

[Four.lean](lean/Four.lean) proves the losing condition and the complete move description from the four-pile rules. [Blocks.lean](lean/Blocks.lean) proves the compressed state bound, the common period and the description by rays. These build on [the three-pile proof](../auxiliary-nim/). The [independent computations](verify.py) compare all replies in 8,832 positions with four-pile minimax and check the example using a second implementation of the three-pile recurrence. The specific period 96 at $b=24,a=1$ was [known previously](STATUS.md).
