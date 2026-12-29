# A game with a billion-step period

[Puzzle](puzzle.png) · [Solution](answer.png) · [Period graphic](billion.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Lean statements](lean/Audit.lean) · [Prior work](STATUS.md)

Put $n$ rooms in a ring. Each has one seat in each of $m$ colors.
In a room every seat is a neighbor of every other seat. Through a
door, only matching colors are neighbors. The graph for $n\ge3$ is
$C_n\square K_m$. For one or two rooms ignore loops and duplicate doors.

To open, take any one seat. Then alternate. Take one or more empty
seats, each next to a seat taken by either player **before your turn**.
The last move wins.

**The winner repeats from the first ring length for every capacity.**
Starting at one room, the last three games in every period always go
**Player 1, Player 2, Player 2**. If there are fewer rooms than seats per
room, Player 2 wins. So a period must have at least $m+2$ games.

At 23 seats per room the shortest period is **1,048,019,148**. Two
computations find 94,497,950 first-player wins. The only common divisor
of those two numbers above 1 is 2, so the only possible shorter block
would repeat twice. But 5 rooms and 524,009,579 rooms are half a block
apart. Player 2 wins the first game and Player 1 the second.

![The billion-step period and the two unequal games half a period apart.](billion.png)

## Try seven rooms

![Rooms A to G form a ring. Each has a red, blue, green and purple seat. Red in A is taken. The other three seats in A and red in B and G are available.](puzzle.png)

<details>
<summary>Reveal the six winning replies</summary>

Take **one other color in A** and **red in either B or G** on the
same turn. Three choices times two directions give all six winning
moves. [Lean checks the rule](lean/SevenRooms.lean) and [counts the 31
legal moves and the six winners](lean/Replies.lean).

![Blue in A and red in B form one winning reply.](answer.png)

</details>

## How long before the winner repeats?

The period $p$ is the shortest block of winners, read in order of
increasing room count starting at one. The wins column counts lengths
within that block that favor the first player. All seats are equivalent
as openings. The minimum period is unchanged if one starts with three
rooms or ignores any finite number of early games.

| Seats | Period | Wins | Seats | Period | Wins |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 3 | 1 | 13 | 131,164 | 11,482 |
| 2 | 10 | 3 | 14 | 17,882 | 1,440 |
| 3 | 22 | 7 | 15 | 79,298 | 7,116 |
| 4 | 46 | 11 | 16 | 31,744 | 2,808 |
| 5 | 31 | 6 | 17 | 929,880 | 83,313 |
| 6 | 216 | 37 | 18 | 128,460 | 11,396 |
| 7 | 674 | 88 | 19 | 459,200 | 41,084 |
| 8 | 398 | 40 | 20 | 1,029,558 | 92,370 |
| 9 | 1,830 | 199 | 21 | 58,546,158 | 5,272,519 |
| 10 | 540 | 35 | 22 | 2,615,318 | 236,187 |
| 11 | 21,738 | 1,945 | 23 | 1,048,019,148 | 94,497,950 |
| 12 | 1,680 | 162 | 24 | 405,500,836 | 36,585,517 |

For four seats the winning lengths are 6, 8, 13, 14, 16, 25, 27, 31,
35, 41 and 44 modulo 46. At five seats they are 7, 10, 17, 19, 26 and
29 modulo 31. [The first ten patterns](patterns.png) show how sharply
the length can change.

[Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=7)
introduced LinkStones. Their Theorems 2 and 9 give the winning lengths
for one to three seats. We use those as checks. The general room
family and the seven-room puzzle are our formulation. The four-seat
room has six internal edges. A square with four edges is a different
graph. See [the search record](STATUS.md) for scope and limitations.

## What is proved where?

* **Lean, every capacity.** [The general theorem](lean/Audit.lean)
  gives the solution at every reachable position, pure periodicity,
  equivalence of openings, the common ending and the lower bound.
  [The proof](PROOF.md) explains the reversible update on two lists.
* **Lean, exact periods through ten.** The [short periods](lean/Small.lean)
  and [residues](lean/Residues.lean) are followed by the checks for
  [seven](lean/Seven.lean), [eight](lean/Eight.lean), [nine](lean/Nine.lean)
  and [ten](lean/Ten.lean) seats. [Minimality](lean/Least.lean)
  rules out every smaller shift, even after an arbitrary starting point.
* **Two C++ computations, one through 24.** [search.cpp](search.cpp)
  discovers the periods without consulting the table. [periods.cpp](periods.cpp)
  checks [the answers](periods.txt) by a separate method. These programs
  verify the large numbers, including the billion-step example. The
  formal proof covers the recurrence. The separate calculations for
  capacities 11 through 24 have no Lean certificate.
* **Python.** [The solver](rings.py) finds and counts winning turns.
  [The independent tests](verify.py) include direct move enumeration on
  small boards and a comparison against uncompressed, labeled pairs.

## Play and verify

Python 3.10 or newer, standard library only. Run these from this directory.

```sh
python -B rings.py 4 7
python -B rings.py 4 7 --board 1 0 0 0 0 0 0
python -B rings.py 5 --period
python -B verify.py
python -B verify.py --full --through 20
```

Room masks use weights 1, 2, 4, 8 for red, blue, green and purple,
then further powers of two for additional seats. The reply contains
only the new stones. The program returns a move of minimum size among
all winning moves, if one exists. Runtime can grow with the gap or
period. Use C++ for large capacities.

The short verification checks the first twelve periods. The larger run
recomputes through 20, checks 1,326,308 counts of pairs of endpoint
sets and 41,312 labeled endpoint cases, and agrees with literal play on
38 boards, 195,828 positions and 49,560,416 moves.

```sh
python -B replay.py --group general --recheck
python -B replay.py --group short --recheck --negative
python -B replay.py --recheck --negative
```

[replay.py](replay.py) uses Lean 4.33.1 and Std, copying the two common
files [Seats](../clique-tree/lean/Seats.lean) and
[TreeGame](../clique-tree/lean/TreeGame.lean) into a fresh directory.
The general group proves the uniform results. The short group adds the
puzzle and exact periods through six. The full run goes through ten.
Set `--jobs 1` to reduce memory use.

For the full period table, build with an optimizing C++20 compiler.
The two programs take inclusive capacity ranges. The longest two
calculations can take several minutes each. [Verification details](PROOF.md#large-periods)
include the four mismatch witnesses for 23 seats.

```sh
c++ -std=c++20 -O3 -march=native search.cpp -o search
c++ -std=c++20 -O3 -march=native periods.cpp -o periods
./search 1 24
./periods 1 24
```

In a Visual Studio x64 developer shell use `cl /std:c++20 /O2 /EHsc search.cpp`
and `cl /std:c++20 /O2 /EHsc periods.cpp`, then run the resulting executables
in this directory. The tests here used the additional compiler option
`/arch:AVX2`. Both programs default to capacities 1 through 20 with no arguments.
