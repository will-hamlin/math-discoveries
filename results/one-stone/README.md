# One stone turns zero into $n+3$

Start with the positions below. A turn follows one arrow, and a player who cannot move loses.

* $T$ has no moves. $U$ can move only to $T$.
* $A_n$ can move to $U$ or to any $B_i$ with $i<n$.
* $B_n$ can move to $T$, to $U$, or to any $A_i$ with $i<n$.

All the $A_n$ are losses. Now put **one stone** beside the game. Either player may take it instead of a move or in addition to a move. The values change as follows.

| Starting position | $A_0$ | $A_1$ | $A_2$ | $A_3$ | $A_n$ |
|---|---:|---:|---:|---:|---:|
| Ordinary value | 0 | 0 | 0 | 0 | 0 |
| With one stone | 3 | 4 | 5 | 6 | $n+3$ |

The whole ordinary game uses only the values 0, 1 and 2. **Three values are necessary** for unbounded growth after adding a fixed heap. With just 0 and 1, an auxiliary heap of size $k$ gives a value at most $2k+1$.

## Which sequences stay periodic?

[Question 5 of Beideman, Bowen and Müyesser](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=20) asks when every fixed auxiliary heap preserves eventual periodicity. The authors already point out that periodicity alone can fail.

[The proof](PROOF.md) gives an exact criterion on the original move graphs and a simple answer for games using only 0 and 1. In that case the longest possible play determines every value. Its parity and the occurrences of each fixed length must be eventually periodic.

**No finite list of heap sizes can test the general property.** Pick any $K$. Use a forced path of length $K$ when the index is a power of two, and length $K+2$ otherwise. Every test through $K$ gives a constant answer. At $K+1$ the sequence detects exactly the powers of two.

For games specified by programs, [the decision problem](COMPUTABILITY.md) is already undecidable with just one legal move at every positive index. In the precise model there, testing all heap sizes is $\Pi^0_3$-complete.

## Check it

Run in this directory with Python 3.10 or newer. [The calculator](kernels.py) computes the values on a game graph without building the auxiliary positions. [The test](verify.py) compares it to literal play.

```sh
python -B kernels.py
python -B verify.py
python -B replay.py --negative --recheck
```

[Lean 4.33.1](lean/Audit.lean) checks the general criterion, the binary formula, the delayed examples and the two-row game. The computability classification is a separate written proof. See [sources and scope](STATUS.md).
