# A clock for any number of Nim heaps

Play Nim on ordinary piles. An extra pile, called the auxiliary, can be reduced on its own or on the same turn as one ordinary pile. What happens to the value as the final ordinary pile grows? This is [Question 2 of Beideman, Bowen and Müyesser](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=18).

Here is a five-pile example. Put **one** stone in the auxiliary pile. Start the ordinary piles at **2, 7, 7,** and **$c$**. From $c=24$ onward, add the following correction to $c$, indexing by its remainder modulo 24.

```text
remainder    0  1  2  3  4  5  6  7
correction  13 11 13 11  5 12  5  9

remainder    8  9 10 11 12 13 14 15
correction  13 11 13 11 12  5  5 12

remainder   16 17 18 19 20 21 22 23
correction  13 11 13 11  5  5 12  9
```

The least period and the first point where it works are **both 24**. At a googol stones in the last pile the value is $10^{100}+13$. In particular, a power of two would never suffice as the period of this table.

## General result

Let $S$ bound the total in all fixed ordinary piles. Neither the auxiliary size $a$ nor the growing pile $c$ counts toward $S$.

* There is one explicit starting point and one additive period valid for **every** such list of piles and every $a$. The least eventual period of the correction can have no prime factor larger than $\max(2,S)$.
* Once $a\ge 1+\lfloor(S+1)^2/4\rfloor$, the value is the sum of all the piles for **every** $c$. This is a sufficient cutoff.
* The same assertions hold when the fixed piles are replaced by an arbitrary impartial game of depth at most $S$. Use its depth in place of their total.

The [proof](PROOF.md) gives the universal formula and an algorithm for the much smaller individual table. The proof tracks pairs of plays through one block. On a cycle, a history bit that varies has to copy another bit. This is what restricts the possible prime factors.

## Reproduce

Run these commands from this directory with Python 3.10 or newer. The last pile is the argument to `--at`. Omit it to compute just the law.

```sh
python -B many.py 1 2 7 7 --at 100 --offsets
python -B verify.py
python -B replay.py --negative --recheck
```

[The solver](many.py) uses no external packages. The number of distinct subpositions and the period can be large. [The independent check](verify.py) enumerates all legal moves in finite boxes and verifies a repeated boundary for the example. [Lean](lean/Audit.lean) checks the general theorems with Lean 4.33.1 and Std. The replay script reads two arithmetic files from [the earlier entry](../auxiliary-nim/). See [sources and scope](STATUS.md).
