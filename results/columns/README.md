# Three changes. Three flips.

[Puzzle](puzzle.png) · [Answer](answer.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Lean result](lean/Flips.lean) · [Prior work](STATUS.md)

Start with a 4 × 8 grid. Keep every horizontal edge. In **every**
column connect rows 1 and 4, then 1 and 3, then 2 and 4, keeping all
previous links. On which of the four boards would you go first?

![Board A has horizontal and vertical links. B adds rows 1 to 4 in every column. C also adds 1 to 3. D adds the remaining pair 2 to 4.](puzzle.png)

In LinkStones, take one dot anywhere to open. On each later turn
take any nonempty set of vacant dots, each joined to a dot taken
**before** the turn. Both players' dots count. Last move wins.

<details>
<summary>Reveal the solution</summary>

![Boards A, B, C and D have four, zero, twelve and zero winning openings.](answer.png)

Go first on A and C. On A open in row 1 or 4 at column 2 or 7.
On C use row 1 or 3 at column 4 or 5, or row 2 or 4 at column
1, 3, 6 or 8. Every start loses on B and D.

Eight is the smallest width with three successive changes of winner.
All such widths are **8, 13, 18, 23, 28 and 33 modulo 35**.
The [formal proof](lean/Flips.lean) checks the exact lists of
winning squares on all four boards and the infinite pattern.

</details>

## Twelve shapes and any length

Choose a connected graph $H$ for one column. Make $n$ copies, joining
matching sites in neighboring columns. This is the Cartesian product
$H\square P_n$. We classify every reachable position for the ten
possibilities up to relabeling on at most four sites, plus two five-site
graphs. Here $n\ge1$. A condition in the right column is necessary and
sufficient for the first player to win.

| Column | Links within one copy | First player wins when |
| --- | --- | --- |
| [Line1](lean/Line1Rule.lean) | One site | $n$ odd |
| [Line2](lean/Line2Rule.lean) | 1–2 | $n\not\equiv 1\pmod3$ |
| [Line3](lean/Line3Rule.lean) | 1–2–3 | Always |
| [Triangle](lean/TriangleRule.lean) | All pairs of three | $n\ge3$, $n\not\equiv 2\pmod4$ |
| [Line4](lean/Line4Rule.lean) | A, the path 1–2–3–4 | $n\ge3$ |
| [Square](lean/SquareRule.lean) | B, add 1–4 | $n\ne2$, $n\not\equiv 3\pmod5$ |
| [Star](lean/StarRule.lean) | 1 joined to 2, 3, 4 | Always |
| [Paw](lean/PawRule.lean) | Triangle on 1, 2, 3 plus 3–4 | $n\ne2$ |
| [Diamond](lean/DiamondRule.lean) | C, add 1–3 to B | $n\ne2$, $n\not\equiv 3\pmod7$ |
| [Complete](lean/CompleteRule.lean) | D, all pairs of four | $n\ge4$, $n\not\equiv 3\pmod5$ |
| [Pentagon](lean/PentagonRule.lean) | Cycle 1–4–3–2–5–1 | $n\not\equiv 1\pmod3$ |
| [Fan](lean/FanRule.lean) | Path 4–3–2–5 plus 1 joined to all four | $n\ge3$, $n\not\equiv 4\pmod{17}$ |

**Five behaves like two.** The pentagon and the two-site column
have exactly the same winning columns, with every row equivalent.
Count the blank columns to the left and right of the opening. Reduce
each count modulo 3. The winning pairs are $(0,1),(1,0),(1,1)$.
[Lean checks the correspondence](lean/SameStarts.lean) at every width.

[Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=2)
solve initial outcomes for the first three paths. Their paper asks
about larger boards, other graph classes and strong solutions.
The four-row and complete-column cases overlap two other results in
this collection. The twelve-shape question and the puzzle are our
formulation. See the [scope and search record](STATUS.md).

## Play

Use Python 3.10 or newer in this directory. Rows and columns start at 1.
These commands list the winning openings, test one start on a huge board
and analyze a turn after one stone at the top left.

```sh
python -B columns.py Diamond 8
python -B columns.py Fan 1000000000000000000000 --start 2 9
python -B columns.py Diamond 8 --board 10000000
```

One digit encodes each column. Rows 1 to 5 carry weights 1, 2, 4, 8
and 16. Add the occupied weights and use digits 0–9, then a–v for
10–31. The third example has **one** winning reply, `a0000000`,
taking rows 2 and 4 in column 1. The reply lists only the added stones.

[columns.py](columns.py) gives the result and can count every winning
move and return one using as few new stones as possible. Supply a
position reached by legal moves. The input check tests consecutive
occupied columns with overlapping rows, which is necessary for reachability.

## Verify

```sh
python -B verify.py
python -B verify.py --full
python -B replay.py --group puzzle --recheck --negative
python -B replay.py --recheck --negative
python -B discover.py
```

The first two commands check the tables at **all lengths** using an
independent algorithm with 47,796 cases and 862,420 transitions.
They also compare the solver against ordinary move enumeration on small
boards. The larger run covers 189,185 reachable positions and 18,973,715
moves including the counts and minimum sizes of winning replies.

[replay.py](replay.py) rebuilds the formal proofs with Lean 4.33.1 and
Std. Choose `--group puzzle` for A–D, `--group core` for the ten small
shapes, or omit it for all twelve. The five-site fan is the most costly
check. Use `--jobs 1` to restrict parallelism. The negative test changes
one outcome and requires rejection by the kernel. The [proof guide](PROOF.md)
describes what is verified and how the tables were found. The optional
[discovery run](discover.py) reproduces them from finite games.
