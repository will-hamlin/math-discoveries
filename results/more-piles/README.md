# One more pile

**How can adding two counters cut 1,996 turns off a game?**

Start with a row of pairs. Each player takes one counter from each of 1 to 1,000 distinct nonempty piles. Whoever takes the last counter wins. Each player first tries to win. The winner plays as fast as possible and the loser tries to hold out.

| Piles of two | Turns | Winner |
| ---: | ---: | --- |
| 1,000 | 2,000 | Second |
| 1,001 | 4 | Second |
| 1,002 | 2,002 | Second |

[Four cards](note.pdf) · [Social post](POST.md) · [A proof with no formulas](#why-it-happens) · [General proof](PROOF.md) · [Research status](STATUS.md)

![One more pile puzzle](puzzle.png)

## Why it happens

With any number of pairs, the second player can win by copying the first player's move on the very same piles. Both counters in those piles are gone, and everyone else still has a pair.

**1,000 pairs.** The first player takes just one counter at a time. The second player must copy. Any other reply leaves at least one single. There are at most 1,000, so the first player could clear them all and then win by copying. That forces 2,000 turns.

**1,001 pairs.** The second player takes one from every pile the first player missed. This is legal because the first player touched between one and 1,000 piles. Now there are 1,001 singles. Whatever the first player takes, the second player takes the rest. Four turns are necessary because two turns cannot clear 2,002 counters and the second player wins on an even turn.

**1,002 pairs.** The first player touches two piles, leaving two singles and 1,000 pairs. The only winning reply clears both singles.

* If a different reply leaves between one and 1,000 singles, the first player can clear those singles and win by copying.
* If it leaves more, it must have touched 999 or 1,000 pairs without clearing a single. The first player takes one from the remaining pair if present, and clears one single. That leaves 1,001 singles for the second player, who loses.

So the first player can force two turns followed by the 2,000-turn game. The second player can keep the game that short by copying the opening. Copying a one-pile opening leaves the four-turn game. Copying any larger opening leaves at most 2,000 counters.

## How far it goes

Replace 1,000 by **any cap k of at least two**. The same three lengths are **2k, 4 and 2k+2**. In fact, with m pairs, the length stays at 2m−2 from k+2 through floor((3k+2)/2).

There are two further theorems for arbitrary pile sizes in slow Moore Nim.

* **Count the piles.** Up to a total of 3k+2, the total and four counts give the winner and exact length. The proof covers many positions of unbounded total too. At 3k+3, a row of singles defeats the three-class description of the losing boards.
* **Add two to a largest pile.** If its size is n and there are M counters outside it, then M ≤ n+2k−1 guarantees exactly two more turns. At M = n+2k, the only change of winner comes from 2k+2 singles. An independent shift for either of two large piles holds for every k ≥ 3 under a bound on the other piles. See the [precise statements and proof](PROOF.md).

The winners and the four-turn middle case [follow from earlier results](../../docs/counter-games-priority.md#43-more-piles). The general questions extend the [two-pile move theorem](../pass-length/). [Status and related work](STATUS.md) records the search and its limits.

## Verify

From this directory in the repository, run

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The first command uses Python's standard library. It recomputes all 3,564 entries used for caps 3 and 4 from the rules and checks the formulas independently. The second uses Lean 4.33.1 and Std. It rebuilds in a fresh directory, runs the kernel checker on every module, [audits the main theorems](lean/Audit.lean) and requires an incorrect answer to fail. It imports the game clock from [shortest-play](../shortest-play/), its base from [seven-piles](../seven-piles/), and auxiliary results from [pass-length](../pass-length/). Keep these directories together. From the repository root, `python -B verify.py --more-piles` includes the formal replay.

Start with [the rules](lean/CapGame.lean), [the main theorems](lean/AllCaps.lean), [the formula](lean/Formula.lean), [the exceptions](lean/Example.lean) and [the extra pile](lean/Cliff.lean). The computational proofs use kernel reduction. The Python data generator is outside the trusted proof.
