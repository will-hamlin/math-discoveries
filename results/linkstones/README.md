# Exactly half the openings win at 8 × 8 LinkStones

**The first player can force a win.** All four corners win. The other
edge squares lose. Of the 36 interior squares, all win except D3, E3,
C4, F4, C5, F5, D6 and E6. That makes **4 + 36 − 8 = 32** winning starts.

Hiromi Oginuma and Masato Shinoda describe the [rules in Section 2](https://arxiv.org/pdf/2612.31793v1#page=2)
and ask who wins on an ordinary 8 × 8 board in [Section 6](https://arxiv.org/pdf/2612.31793v1#page=12).
They leave the winner unspecified. The result here answers that question
and classifies all 64 openings under perfect play.

![Complete map with rules for the game and outcomes for the first player](openings.png)

[Three-page illustrated proof outline](note.pdf) · [Literature check](STATUS.md)

## Why moving one square matters

Place one stone anywhere. Take turns adding one or more stones. Each new
stone must share an edge with a stone from an earlier turn. Whoever fills
the board wins.

Start at **A1**. If your opponent plays just B1 or just A2, answer with
B2. If they take both, play A3, B2 and C1 together. Each of these answers
gives your opponent a losing board. Now try starting at **B1**. Your
opponent can take A1 and B2 together. You see the very same L as in the
first diagram, but now it is your turn on that losing board.

![The three possible second moves after A1 and a winning reply to each](corner.png)

## Ten cases cover the board

Rotations and reflections preserve every rule. Each row below represents
all squares obtained by turning or flipping the board. The last column
gives one winning second turn whenever the first move loses. Play all
listed stones together. Apply the same turn or flip to the answer.

| Opening | Squares represented | Winner | Winning second turn |
| --- | ---: | --- | --- |
| A1 | 4 | First | — |
| B1 | 8 | Second | A1 and B2 |
| C1 | 8 | Second | B1, D1 and C2 |
| D1 | 8 | Second | C1, E1 and D2 |
| B2 | 4 | First | — |
| C2 | 8 | First | — |
| D2 | 8 | First | — |
| C3 | 4 | First | — |
| D3 | 8 | Second | D2, C3, E3 and D4 |
| D4 | 4 | First | — |

## A puzzle you can solve by hand

[Try the four-square endgame](puzzle.png) before reading on. Every square
is full except A1, B1, A2 and C3. Only A1 is out of reach. You can take any
nonempty subset of the other three, so you have seven moves. Which wins?

<details>
<summary>Show the answer</summary>

**Take C3 alone.** Touch B1 or A2 and you make A1 playable. The other
player can immediately fill every remaining square. Playing just C3 makes
the other player touch B1 or A2 first, so you get the last move. This
also explains how a square that opens nothing can matter.

[Puzzle.lean](lean/Puzzle.lean) proves C3 is the unique winning move. Its
proof uses the general lemmas about traps, with no reply table.

</details>

## How the proof reaches the end of the game

The game is finite. A board loses for the player about to move exactly
when every legal move gives the next player a win.

**A free extra stone.** Suppose you can fill a square without making any
new square playable. Call it a *spare*. Imagine it already filled, with
your turn still to come. If that board loses, take the spare alone. If it
wins, take the spare and the winning move together. All of those squares
were already playable. Either way, you leave your opponent a losing board.

**Traps.** Call an empty square *waiting* if it is not yet playable. A
waiting square with no waiting neighbour is a trap. You cannot take it
on the same turn you make it playable. As the waiting set only shrinks,
exposing it gives your opponent a spare. We can discard every move that
does this, including moves that also place stones elsewhere.

To record a position without a spare, hide each trap and all playable
squares next to it. Those hidden playable squares stay next to a waiting
trap until someone exposes it. They cannot become spares in the meantime.
The trap touches no other waiting square, so it cannot affect which of
those become traps. Thus the following update works on the remaining
sets alone. The precise statement is `trim_step` in [Proof.lean](lean/Proof.lean).

* Write **W** for the remaining waiting squares and **B** for the remaining
  playable ones.
* For a nonempty selection **M** from **B**, let **X** be the squares in
  **W** touching **M** along an edge.
* Remove **X** from **W**. Remove **M** from **B** and add **X** to **B**.
  Test for a spare, then hide any new traps and their playable neighbours.

**Induction.** With no spare and no remaining playable square, all legal
moves expose a trap, or the board is full. Either way the position loses.
For a more complicated pattern, try every nonempty selection from **B**.
If a selection gives the opponent a spare, it loses. For each other
selection, supply a legal reply that leaves no spare and goes back to a
pattern already proved losing. This proves the current pattern loses on
every board without a spare that matches it.

**Independent pieces.** Draw edges between waiting squares and from
each playable square to its waiting neighbours. Two playable squares
cannot make one another playable, so an edge between them is irrelevant.
If the resulting graph falls into pieces that each lose, so does their
union. An opponent can move in several pieces at once. If any one gives
us a spare, we win. Otherwise we combine the replies in every piece
they touched, leaving all pieces losing again. Each move makes progress,
so the argument terminates.

The [opening table](openings.xz) contains **6,165 patterns**. Of those,
3,502 split into independent pieces. The other 2,663 have 11,896,593
nonempty selections in total after hiding traps. Of these, 10,771,947
give a spare and **1,124,646** have explicit checked replies. Using
symmetry adds 8,073 references to reflected patterns, for 14,238 proved
rows in Lean. These figures count the checks in this proof. Many games can
reach the same pattern.

A [separate table](replies.xz) proves just the A1 opening and the three
illustrated replies, without splitting or reflecting patterns in its
verification. It uses 7,932 rows. Of 6,786,500 selections, 5,808,959 give
a spare and 977,541 have explicit replies. These counts belong to a
separate proof and should not be added to the first table's counts.

## Verify the results

Run these commands from this directory with Python 3.10 or newer. No
third-party Python packages are needed.

```sh
python openings.py
python check.py
python -m unittest -v test_check
```

The first command checks the full table and prints the board. The second
checks the separate corner table. The tests check the diagrams, all
symmetries, the splits and the rejection of altered replies. They also
compare the reduction with direct play for all 4,096 ways to fill a 3 × 4
corner with all other squares occupied.

For the formal proofs, install [Lean](https://lean-lang.org/) with the
toolchain `leanprover/lean4:v4.33.1`, then run

```sh
python replay.py --recheck
```

The script verifies the statement pins and reply tables, builds the proofs
in a fresh temporary directory and runs the kernel checker again. Allow
several minutes and a few GB of memory. No Mathlib installation is needed.
Use `--bin DIR` for a nonstandard toolchain location. Omit `--recheck` to
skip the second check. Use `--openings-only` to prove just the full map or
`--corner-only` for just the corner and the illustrated replies. To try a
small proof without either table, run `python replay.py --puzzle-only --recheck`.

* [Common.lean](lean/Common.lean) defines the board, neighbours by row and
  column, a legal turn and the recursive win condition. Bit zero is A1,
  bit one B1 and bit eight A2. The first move places one stone. The player
  about to move after it is the second player, so a winning opening
  corresponds to the negation of `Wins` on that board.
* [OpeningGoal.lean](lean/OpeningGoal.lean) states the rule for every
  square and the exact count. [Goal.lean](lean/Goal.lean) states the
  separate corner goal. Both statements are hashed together
  with [the rules](lean/Common.lean), and `replay.py` checks those hashes. Readers can compare
  these short files directly with the paper.
* [Proof.lean](lean/Proof.lean) proves the geometry, spare lemma, trap
  reduction and induction used for each row. [Pieces.lean](lean/Pieces.lean)
  and [Combine.lean](lean/Combine.lean) handle independent pieces.
  [Symmetry.lean](lean/Symmetry.lean) and [Bits.lean](lean/Bits.lean)
  justify the reflections.
* [Packed.lean](lean/Packed.lean) proves that checking many moves together
  with integer bit operations covers every subset and verifies each reply.
  [prepare.py](prepare.py) and [openings.py](openings.py) supply hints.
  [Replay.lean](lean/Replay.lean) constructs proof terms that Lean's kernel
  checks. Neither the Python verifier nor the C++ search is a logical
  premise.
* [Book.lean](lean/Book.lean) checks the opening table. [Classify.lean](lean/Classify.lean)
  reduces the goal to ten boards. [All.lean](lean/All.lean) supplies all
  ten results and proves `LinkStones.all_openings : OpeningGoal`.
* [Result.lean](lean/Result.lean) proves the separate corner theorem and
  its three replies. [Compare.lean](lean/Compare.lean) checks that theorem
  against the corner goal. The axiom reports list only `propext`,
  `Classical.choice` and `Quot.sound`.

## Reproduce the search, if desired

[search_all.cpp](search_all.cpp) discovers the full table. [search.cpp](search.cpp)
discovers the corner table. Both are optional C++20 programs. For example,
to reproduce and compare the full table in a POSIX shell, run

```sh
c++ -std=c++20 -O3 search_all.cpp -o search_all
python -c "import lzma,pathlib,subprocess; raw=subprocess.check_output(['./search_all']); assert raw==lzma.decompress(pathlib.Path('openings.xz').read_bytes()); print('Identical')"
```

On Windows, run `cl /std:c++20 /O2 /EHsc search_all.cpp` from a Visual
Studio developer shell and use `./search_all.exe` in the Python command.
The full search uses roughly 0.8 GB for its cache. For the corner version,
replace `search_all` with `search` and `openings.xz` with `replies.xz`.

Both tables use little-endian unsigned 64-bit integers. After the row
count, each row holds the two masks W and B, the number of replies, then
the reply masks in descending order of the opponent's nonempty submasks
of B, skipping moves that leave a spare. Rows solved by a split store
zero replies. The verifier recomputes the split.

## Credit and scope

Related work by [Eucaristo](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/linkstones-split/README.md) and [Stone](https://github.com/blakestone-x/math/blob/3db42f79fd95f165d3f183d34e41e12df0b788b5/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex)
uses the observation about a playable vertex with no waiting neighbour.
Those results concern different graph classes. The [Proof Index](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/docs/explore/q35.html)
separately lists the standard board question.

The discovery, formalization and explanatory materials were produced with
OpenAI Codex. The paper's authors posed the question. This package makes
no claim of publication priority or peer review.

[Back to the catalogue](../../CONTENTS.md)
