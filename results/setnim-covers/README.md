# Why the third stone matters

[Catalogue](../../CONTENTS.md) · [Proof](PROOF.md) · [Prior work](STATUS.md) · [Lean](lean/Audit.lean) · [Classifier](classify.py)

Seven piles are named $a,b,c,d,e,f,x$. A move removes some stones from each of any nonempty set of piles, with one restriction. **Never touch all three piles of any of these four triples in the same turn.**

$$
abc,\qquad adx,\qquad bex,\qquad cfx.
$$

With up to two stones per pile, the losing positions have a simple description. Start at zero. For each triple you choose, put one stone on each of its piles. Every position made this way within that limit loses, and these are all the losses.

**The first failure needs three stones in one pile.** Add the last three triples. The result has a winning move.

| | a | b | c | d | e | f | x |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $adx+bex+cfx$ | 1 | 1 | 1 | 1 | 1 | 1 | 3 |
| Leave $abc$ | 1 | 1 | 1 | 0 | 0 | 0 | 0 |

Empty $d,e,f,x$ together. This leaves a forbidden triple with one stone per pile. Whatever the other player takes, you may take the rest.

## A finite test for every SetNim game

Kadam, Dufour and Heubach ask in [Open Problem 1](https://arxiv.org/pdf/2604.02587v1#page=28) when the losing positions are exactly the sums of invariant vectors. Such a vector adds one stone to a fixed set of piles without changing who wins, from any position.

List the **minimal forbidden sets**, called circuits. Take $r$ to be their largest size, or zero for an empty list. Form all sums of their indicator vectors with no pile higher than $r$.

**The answer is yes exactly when there is no legal move from one such sum to another.** If the test passes, the circuits generate all losses at arbitrary heights. Every nonzero binary losing position is then invariant.

The unrestricted algebraic equivalences follow from [Horrocks's 2010 theorem](https://doi.org/10.37236/356). Here we give a sharp finite bound, a test using covers and a family that needs the entire bound for every $r\ge 2$. The seven-pile puzzle above is the case $r=3$.

## Try your own game

From the repository root, give the [classifier](classify.py) one word per minimal forbidden set, or use `--facets` with the maximal legal sets. Each character names one pile.

```console
python -B results/setnim-covers/classify.py abc adx bex cfx
python -B results/setnim-covers/classify.py --facets ab bc cd da
```

The first returns the move above. The second passes. The classifier uses minimal covers and does not construct the whole box.

## Verification

```console
python -B results/setnim-covers/verify.py
python -B results/setnim-covers/replay.py --recheck --negative
```

The [independent checks](verify.py) compare the cover method with direct play on every game with one through four piles in which each single pile can move. They also check every reported obstruction through five piles. Of 6,894 labeled five-pile games, 532 pass.

[Board.lean](lean/Board.lean) defines the moves and invariance. [Covers.lean](lean/Covers.lean) proves the cutoff and describes every invariant when the test succeeds. [Sharp.lean](lean/Sharp.lean) checks the sharp examples for every $r\ge3$. The three-pile example at $r=2$ and the faster minimal-cover implementation are justified in the written proof.
