# All, none, all

[Illustrated note](note.pdf) • [Proof](PROOF.md) • [Literature check](../columns/STATUS.md#cylinders-and-tori) • [Run the solver](#play-and-verify)

**On three circular rows, every opening wins at nine columns. Every
opening loses at ten. Every opening wins again at eleven.** That gives
27, 0 and 33 winning squares on three consecutive boards.

![Three circular boards have 27, zero and 33 winning openings at nine, ten and eleven columns.](openings.png)

## How to play

The squares touch along sides. Join the left edge to the right, keeping
the same row. The top and bottom stay apart. This is $P_3\square C_n$,
with duplicate edges and loops ignored at widths one and two.

Take one square to open. Then take turns choosing **one or more** empty
squares. Each has to touch a square taken by either player **before this
turn**. The last player to move wins.

## Your turn

![I took a square on the outside of a 24-column ring. Pick any nonempty subset of its neighbors L, M and R. Which of the seven choices wins? What changes at 27 columns?](puzzle.png)

<details>
<summary>Show both winning moves</summary>

At 24 columns, **take L and R**. Leave the middle alone. At 27,
**take L, M and R**. Each is the only winning reply to that opening.

![At 24 columns take both horizontal neighbors. At 27 also take the adjacent middle square.](answer.png)

</details>

## Every opening

From **20 columns** onward, divide the width by three. Any column in a
winning row works. The two edge rows are the outer and inner rings.

| Remainder | Winning rows | Winning squares |
| ---: | --- | ---: |
| 0 | None | 0 |
| 1 | Both edge rows | $2n$ |
| 2 | Middle | $n$ |

For $1\le n<20$, an edge row wins at **1, 3, 6, 9, 11, 12, 16**.
The middle wins at **2, 5, 9, 11, 14, 16**. [See all 19 widths.](patterns.png)

The shortest repeating block of winners has length three. **Every**
eventual period is divisible by three, and **every** possible starting
point is at least 20. The winner at 19 differs from the winner at every
larger width congruent to 19 modulo three.

## Every winning reply from 25 columns

| First square taken | Remainder 0 | Remainder 1 | Remainder 2 |
| --- | --- | --- | --- |
| Either edge row | Take all | No win | Take one |
| Middle row | Take one | Take all | No win |

**Take one** means either horizontal neighbor. **Take all** means
every neighbor, including the vertical ones. [The diagrams](replies.png)
show all six cases. The board in the puzzle at 24 columns is the last
exception. The puzzle at 27 illustrates the permanent rule.

## Prior work and proof

Oginuma and Shinoda introduced LinkStones. Their [Theorem 2](https://arxiv.org/pdf/2612.31793v1#page=2)
treats one and two circular rows. Their toroidal three-row board joins
the two edge rows, which changes the game. Here we extend the circular
case. The puzzle is our example. See the [search record](../columns/STATUS.md#cylinders-and-tori)
for sources, scope and limitations.

A [table with 3,237 states](table.txt) recognizes losing positions at
any width. Read from an occupied column, one column at a time, around
the ring. A second calculation checks that the table marks a board if
and only if no legal move reaches another marked board. This verifies
all widths at once. The [proof guide](PROOF.md) explains why the check
is finite. The [Lean statements](lean/Audit.lean) cover the move rule,
all reachable positions, openings, exact onset, replies and the puzzle.
The move counting and choice of a smallest turn are Python features.

## Play and verify

Run in this directory with Python 3.10 or newer. No packages are needed.

```sh
python -B cylinder.py 11
python -B cylinder.py 24 --reply top
python -B cylinder.py 27 --reply top
python -B cylinder.py --board 1 0 0 0 0 4 7
python -B verify.py
python -B verify.py --full
```

Use weights 1, 2 and 4 for the top, middle and bottom squares in each
column. Add the weights of the taken squares. The output lists just the
new squares, in the original order. A position after the opening must
have a nonempty connected set of occupied squares.

[verify.py](verify.py) checks the recurrence on 60,091 states and
245,023 transitions. It separately enumerates all plays through width
four, or through six with `--full`. The latter tests 83,340 positions
and 11,355,534 moves, including the move count and minimum move size.

```sh
python -B replay.py --logic --recheck --negative
python -B replay.py --recheck --negative
```

[replay.py](replay.py) uses Lean 4.33.1 and Std in a fresh directory.
Keep [Game.lean](../columns/lean/Game.lean) at its relative location.
The first command checks the general proof and its conditional results.
The second also verifies the nine exhaustive cases and combines them
to remove the condition. Allow substantial time for the second command.
Use `--jobs 1` for lower memory use. The negative test changes the
answer at a full one-column board and requires the kernel to reject it.

To reproduce the **discovery** step, compile [discover.cpp](discover.cpp)
with a C++20 compiler. The proof checks only the resulting table.

```sh
c++ -O3 -std=c++20 discover.cpp -o discover
./discover > candidate.txt
diff -w table.txt candidate.txt
```
