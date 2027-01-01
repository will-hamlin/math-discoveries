# When nobody can force a win

A player can force a win if they can make the last move against every combination of replies from all the other players. A game can have a last mover even when **no individual can guarantee being that mover**.

Miller, Sosis and Ye's [Theorem 1.8](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=3) gives a sufficient bound of $3(c+1)^2$ for $p\ge c+2$ players. Here is the least cutoff for that whole range, plus the forcing player at every earlier start.

Use the [same denominations and moves](../winner-thresholds/PROOF.md). Let $b=c+1$, $D=b^2-\mathbf1_{k=1}$ and let $F$ denote the fourth denomination. Number players **from zero**, starting with the first mover.

| Parameters | First $N$ such that nobody can force a win for any $n\ge N$ |
|---|---:|
| $c=1$ | $F$ (5, 7 or 8) |
| $c\ge2$ and $p=c+2$ | $2D+2b$ |
| $c\ge2$ and $p\ge c+3$ | $D+2b$ |

The forcing seat is given below. Set $a=F-D$ for $c=1$, and $a=2b$ otherwise.

| Initial units $n$ | Seat |
|---|---:|
| $0\le n<D$ | $(\lfloor n/b\rfloor-1)\bmod p$ |
| $D\le n<D+b$ | $c$ |
| $D+b\le n<D+a$ | $c+1$ |
| $2D+b\le n<2D+2b$, only for $c\ge2$ and $p=c+2$ | $c$ |
| All remaining starts | None |

At a terminal start we credit the previous seat by convention. For all starts with a move the winner makes the last move.

**An isolated return.** For $c=2,k=1,p=4$ nobody can force a win from 14 through 18. Seat 2 can force one at 19, 20 and 21. From 22 onward nobody can. With five players the return disappears.

[Proof](PROOF.md) · [Sources and scope](STATUS.md) · [Lean classification and sharpness](lean/Result.lean) · [Calculator](verify.py)

```sh
python -B results/multiplayer/verify.py
python -B results/multiplayer/replay.py --negative --recheck
```

Python checks 14,220 starts across 120 games by evaluating every seat against all replies. Lean 4.33.1 verifies the general statements, reusing the [uniform move model](../zeckendorf/lean/Moves.lean) and [opening calculations](../winner-thresholds/lean/Rows.lean).
