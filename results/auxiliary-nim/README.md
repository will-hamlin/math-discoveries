# One pile tests the whole range

[Catalogue](../../CONTENTS.md) · [Proof](PROOF.md) · [Source and scope](STATUS.md) · [Lean](lean/Window.lean)

In Auxiliary Nim a move can shrink the first pile, one other pile, or both. Write $G(a,b,c)$ for the position's Sprague–Grundy value. Its largest possible value is the sum $a+b+c$.

**Suppose the last pile has 41 stones and the middle pile could have anything from 0 to 29. How many stones in the first pile guarantee the maximum?**

Seven. At six, the middle pile of size eight gives 39 instead of 55. At seven it gives 56, and every other middle pile also reaches its own maximum.

Here is how to find both numbers before playing.

1. Take the first power of two strictly above 29. That gives 32.
2. Reduce 41 modulo 32. The remainder is 9.
3. The powers of two on either side of 9 are 8 and 16. The lower one is the **only pile you need to test**. The distance to the upper one, $16-9=7$, is the **exact guarantee**.

In general let $B$ bound the middle pile, $M$ be the first power of two strictly greater than $B$ and $r=c\bmod M$. A zero remainder gives a guarantee of zero. Otherwise choose the power of two $p$ with $p\le r<2p$. Then

$$
\left(\forall b\le B,\ G(a,b,c)=a+b+c\right)
\iff G(a,p,c)=a+p+c
\iff a\ge 2p-r.
$$

If $r$ itself is a power of two, take $p=r$. Below the threshold the test pile misses by exactly $2p$.

This proves [Conjecture 3 of Boros, Gurvich, Ho and Makino](https://arxiv.org/pdf/1504.06926v2#page=15). The authors ask about positions near either end of a power-of-two block. The formula finds additional intervals inside the block and supplies a witness wherever the guarantee fails.

## Check it

From the repository root, run

```console
python -B results/auxiliary-nim/verify.py
python -B results/auxiliary-nim/replay.py --recheck --negative
```

The first command computes the move sets directly for 52,224 positions and checks every initial segment. The second builds the proofs in a clean directory with Lean 4.33.1 and Std, audits the axioms, runs `leanchecker` and tests that changing an answer breaks the proof.

[Game.lean](lean/Game.lean) defines the game and its value. [Window.lean](lean/Window.lean) proves the published claim (`conjecture3`), the exact threshold (`sharp`) and the one-pile test (`one_test`). [Audit.lean](lean/Audit.lean) lists the declarations checked. No finite search is assumed by the general theorems.
