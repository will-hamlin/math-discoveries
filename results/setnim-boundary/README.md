# When is adding one everywhere unique?

[Catalogue](../../CONTENTS.md) · [Proof](PROOF.md) · [Sources and scope](STATUS.md) · [Lean](lean/Audit.lean)

A move in SetNim lowers any nonempty subset of piles contained in an allowed set. A binary vector is **invariant** if adding it preserves who wins from every position. We omit the zero vector.

Kadam, Dufour and Heubach ask in [Open Problem 2](https://arxiv.org/pdf/2604.02587v1#page=29) when the vector of all ones is the only invariant. The answer uses games with **one pile held at zero**. Call those the deletions. A losing position in any deletion is a boundary loss.

## Two tests

1. **Does adding one everywhere preserve the winner?** The full set of piles must be forbidden. For every ordered pair of distinct boundary losses $b,c$, mark the places where $c_i-b_i$ is strictly below its maximum. The marked set must be forbidden every time.
2. **Is that the only nonzero invariant?** Color the piles red and blue, using both colors. In the deletion of pile $i$, try adding one to all piles of the opposite color from $i$. Every coloring must fail in at least one deletion.

Both tests must pass. They are necessary and sufficient. The first test can involve infinitely many pairs. It becomes a decision procedure, along with the second test, if the deletion losing sets are given by formulas in integer addition and order.

## A finite special case

When each deletion has its losing positions closed under addition, there is a simpler answer. **All ones is the unique invariant exactly when the full set is forbidden and every proper subset is legal.** Use the [finite test from the preceding result](../setnim-covers/) to recognize this class from the moves.

The [pentagon example](PROOF.md#the-pentagon) shows why the general answer needs more than this special case. On five piles around a circle, where a turn can reduce a single pile or two neighbors, all ones is the unique invariant even though none of the deletions has additive losses.

## Verification

From the repository root, run

```console
python -B results/setnim-boundary/verify.py
python -B results/setnim-boundary/replay.py --recheck --negative
```

The first compares the tests with direct play in 126 small games and checks the pentagon through height five. The second checks the unrestricted deletion criterion in [Layers.lean](lean/Layers.lean) and the additive case in [Deletions.lean](lean/Deletions.lean). The scripts share the [game model](../setnim-covers/lean/Board.lean) and [circuit lemmas](../setnim-covers/lean/Covers.lean) with the previous entry.
