# Five players, three against two

In the ordinary Fibonacci game, **players 3 and 5 can never force a win together**. Replace player 5 with player 4 and their team can force a win at ten ones. At eleven, every pair loses. That remains true at every larger start.

Players 1 through 5 take turns in that order, cycling back to player 1. The pair and the other three players form two teams. Each team wants one of its players to make the last move. Start with $n\ge2$ ones.

| Game | First denominations | Last start where any pair wins | Three win for every seating from |
| --- | --- | ---: | ---: |
| Fibonacci | 1, 2, 3, 5, 8 | 10 | **11** |
| Tribonacci | 1, 2, 4, 7, 13 | 27 | **28** |
| Four-term | 1, 2, 4, 8, 15 | 61 | **62** |

At each last exception exactly two pairs can force a win, **3 and 4** or **4 and 5**. The [complete lists](WINS.md) give all 157 winning combinations of a starting number, game and pair.

For example, start with four ones. After player 1 makes a two, player 2 can either make another two or play $1+2\to3$. Making another two lets player 3 finish with $2+2\to1+3$. Choosing $1+2\to3$ ends the game on player 2’s turn. A team has a forced win only when it can beat every reply.

## Why seats matter

Suppose the same board occurs in two games one turn apart. Players 3 and 5 never have consecutive turns, so they never control both games at the same time. If that pair had a winning strategy in both, follow its strategy in whichever game it controls and copy the move into the other game. The boards stay identical. The two last moves are one turn apart, so they cannot both belong to the pair.

The [short proof](PROOF.md#why-seats-3-and-5-cannot-force-a-win) uses this observation to settle seats 3 and 5 by hand. The general proof uses it to rule out collections of mutually incompatible winning strategies.

## Scope and checks

The [published alliance theorem](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=15) starts at six players. This is a five-player extension for $c=1$ and $k=1,2,3$. See [the earlier entry for six or more players](../two-allies/) and [the source comparison](STATUS.md). We make no assertion here for $k\ge4$.

* [Lean](lean/Final.lean) checks the exact least cutoffs, winning strategies for seats 3 and 4 one below each cutoff, and the Fibonacci impossibility for seats 3 and 5. The [replay](replay.py) builds the proof terms from the certificates and rechecks them against the game rules.
* The [first checker](verify.py) uses the pair’s absolute seat numbers and a proof by contradiction for large starts. The [second](independent.py) rotates seats, computes wins for the three-player team and independently searches the resulting Boolean constraints. Both check the complete win lists using the Python standard library.

From the repository root, run

```sh
python -B results/five-players/verify.py
python -B results/five-players/independent.py
python -B results/five-players/replay.py --recheck --negative
```

The last command requires Lean 4.33.1 and Std. It uses a fresh temporary directory and also tests that Lean rejects a move that produces an extra two. The original SAT search is unnecessary for reproduction.

[Proof](PROOF.md) · [Complete win lists](WINS.md) · [Sources](STATUS.md) · [Catalogue](../../CONTENTS.md)
