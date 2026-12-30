# One more counter

[Puzzle](puzzle.png) · [Answer](answer.png) · [Play offline](play.html) · [Post and alt text](POST.md) · [Illustrated note](note.pdf) · [Proof](PROOF.md)

Take one counter from each of any nonempty selection of three piles, or take coins from a separate bank. Last move wins. With six coins in the bank, the piles 3, 4, 6 have a unique winning opening. Adding one counter to the last pile takes that opening away. A second counter gives a different unique win.

**The result.** We give a formula for the Sprague–Grundy number of every triple in normal slow Moore Nim with cap three. The [six-coin sequence](lean/Bank.lean) works for every odd first pile and larger even second pile when the last pile runs from one below their sum to one above. [Gurvich, Heubach, Ho and Chikin](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7) give the cap-two formula in Theorem 1 and the all-even zero test in Theorem 2. See the [scope and searches](STATUS.md). No priority claim.

## Calculate or play

Open [play.html](play.html) locally to try all three versions or enter your own numbers. The command line accepts four nonnegative integers in the order A, B, C, bank. Letter combinations take one counter from each named pile.

```text
python -B piles.py 3 4 6 6
python -B piles.py 3 4 7 6
python -B piles.py 3 4 8 6
```

## Verification

```text
python -B verify.py --full
node check-play.cjs
python -B replay.py --recheck --negative
```

* [Python](verify.py) checks the rule in the finite region, computes 357,911 labeled triples independently in full mode, and compares every winning action in 49,130 games with a bank. It also tests large integers along the boundaries. The default run uses smaller independent tables.
* [Node](check-play.cjs) tests the offline game and its controls without external libraries. The calculator uses integer arithmetic throughout.
* [Lean](replay.py) uses 4.33.1 with Std. Pass `--bin` if the toolchain is outside elan. [Formula](lean/Formula.lean) defines the lookup. [Box](lean/Box.lean), [Shrink](lean/Shrink.lean) and [Reduce](lean/Reduce.lean) prove the local mex equation for all sorted inputs. [Labels](lean/Labels.lean) and [Mex](lean/Mex.lean) give the unique value assignment for the actual moves, even on unsorted piles. [Seven](lean/Seven.lean) and [Bank](lean/Bank.lean) verify the high-value conditions, winning rule and unique replies. The replay checks [axiom reports](lean/Audit.lean), optionally replays each module with leanchecker, and tests that an altered winning move fails.
