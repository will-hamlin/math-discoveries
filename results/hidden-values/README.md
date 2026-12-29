# One letter changes the winner

[Play offline](play.html) · [Puzzle](puzzle.png) · [Answer](answer.png) · [Shortcut](proof.png) · [All edits](edits.png) · [Blank-card jump](jump.png) · [Printable note](note.pdf) · [Post and alt text](POST.md)

You see ten cards and a coin.

**blank   A   AB   BC   CD   DE   EF   FG   GH   HI**

Nine blank bonus cards are hidden, one per letter. Each turn take the coin by itself, or take any nonempty collection of face-up cards. At the end of that turn, turn up the bonus for each letter taken, once per letter over the whole game. Newly revealed bonuses can first be taken next turn. Last move wins.

Of **1,024 moves**, only taking the blank and A together wins. Write H on the FG card. All 1,024 moves now lose. To check this by hand, repeatedly erase a letter everywhere if it occurs by itself on some card. The count drops from nine to six. With one free card and one coin, odd wins.

## Results

* [One-coin strategy](PROOF.md). Find every winning move for arbitrary card labels. This also works with a pile of $r$ coins when each bonus has at least $r$ identical copies including itself. Every bonus is an individual card.
* [The full value](PROOF.md#the-complete-value-when-every-bonus-erases). When the erasures clear all letters, the Jenkyns–Mayberry expression gives the exact balancing pile using just the counts of hidden, free and remaining cards. The proof includes the version with uniform groups of bonuses. Adding one blank to the deck with all nonempty subsets of ten letters can move the value from **9 to 1,037**.
* [Adding one letter](EDITS.md). A formula for which additions flip the winner at every size, and a written proof of the balancing pile for every single edit. In the puzzle 20 of the 64 additions flip the winner. Seven instead change the balancing pile from two to four.
* [Formal scope](lean/Audit.lean). Lean verifies the parity criterion, every winning move in the grouped test, both complete-erasure formulas, the general blank-card jump, the opening count and one-coin answers at all deck sizes, and the number of edits flipping the winner. The stronger all-size table of values for the edits in [EDITS.md](EDITS.md) is a separate written argument.

The question comes from a research direction in [Oginuma and Shinoda, §6](https://arxiv.org/pdf/2612.31793v1#page=12). The deck describes play after the first stone when no two hidden vacancies are adjacent. The coin pile is optional and separate. These are our specific questions. See [prior work and limits](STATUS.md).

## Play the puzzle

Save [play.html](play.html) and open it in a browser. It is self-contained and makes no network requests. Choose FG or FGH to switch decks. The computer takes the other side and can also open. Hints use the one-coin proof. Crossed-out letters have already revealed their bonuses.

Run `node check-play.cjs` with Node.js 18 or newer for the [standalone test](check-play.cjs). It reads the JavaScript from the game and checks its hints and computer moves by direct win/loss recurrence in all 327,620 card states across both decks, with and without the coin. This test is separate from the formal proof.

## Reproduce the counts

From this folder, use Python 3.10 or later with its standard library. Keep the sibling [tree-values](../tree-values/) folder for the direct graph test and Lean imports.

```text
python -B cards.py
python -B cards.py --extra 6 7
python -B cards.py --size 99
python -B cards.py --jump
python -B verify.py --full
```

[verify.py](verify.py) directly computes the first missing value after each card move. It keeps the identities of the original cards and the count of exposed bonuses taken. Its small tests also use separate vertices for individual bonuses. It checks all 204 legal additions on decks of one through nine labeled cards, the count formula through 50, 70,144 small binary incidence matrices with group sizes one through three, and 162 chains with extra blanks and up to four copies per bonus. For matrices with an unused letter the inaccessible bonuses are omitted.

For a second calculation, compile [direct.cpp](direct.cpp) with C++20. On Windows use `cl /std:c++20 /O2 /EHsc direct.cpp` in a developer shell and pass `--direct direct.exe`. On Linux or macOS use the commands below.

```text
c++ -std=c++20 -O3 direct.cpp -o direct
python3 -B verify.py --full --direct ./direct
```

This program uses 19 separate bits and solves both win/loss recurrences independently of the value calculation. Across the original and all 64 edited decks it visits **11,185,454** reachable card positions and considers **5,419,345,681** card transitions. These counts sum over decks, excluding coin moves. Columns of [edits.txt](edits.txt) are zero-based card and letter indices, value, number of winning moves, winning mask or zero, positions and card transitions. The first row uses −1 twice for the original. Bit zero is the blank and bit one is A.

## Verify the proof

```text
python -B replay.py --recheck --negative
```

Use Lean 4.33.1 with Std. [The script](replay.py) compiles a clean copy, checks all 125 listed axiom reports, runs leanchecker and requires a deliberately wrong count of 19 flips to fail. Allowed axioms are propext, Classical.choice and Quot.sound. No mathlib is needed.
