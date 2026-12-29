# Two stars and five extra edges

[Illustrated note](note.pdf) · [Proof](PROOF.md) · [Winning moves](twins.py) · [Any small graph](graph.py) · [Prior work](STATUS.md)

Start with two stars of 12 spokes each. Give one of them a five-edge
tail. On each turn cut one or more edges that all touch the same dot.
Every remaining piece stays in play. Whoever makes the last cut wins.

**Exactly one of the 12,294 possible cuts wins. Can you find it?**

![Two stars with twelve green spokes each and a five-edge blue tail on the right star.](puzzle.png)

<details>
<summary>Show the winning move and the rule for every size</summary>

**Cut the middle edge of the tail.** The three pieces now have game
values 12, 14 and 2. Their binary XOR is zero. You can restore this
balance after every move your opponent makes.

![The middle edge is marked and the three binary values are 1100, 1110 and 0010.](answer.png)

Twelve is the only positive spoke count with just one winning move.
At eight there are [71 ways to win](counts.png), and at sixteen there
are 4,369. The extra wins come from cutting any four spokes at eight,
or any five at sixteen, on the side with the tail.

Here is [a winning strategy](rule.png) for any positive number of
short spokes on each side. Keep the tail at five edges.

* Odd? Cut one short spoke and the first edge of the tail together.
* Multiple of four? Take the middle edge of the tail.
* Two more than a multiple of four? The second player wins.

[Check uniqueness at twelve](unique.png) · [All winning moves](PROOF.md#2-every-winning-cut)

</details>

## What repeats?

Pick a dot on **any finite graph**. Attach $s$ extra leaves there.
Let $f(s)$ be the game value. Then $f(s)-s$ is eventually periodic.
For instance, with a path of five edges as the original graph, the
differences from eight leaves onward are [5, 2, 0, 5](period.png)
forever. The values attained over all leaf counts miss just 0, 1 and 12.

The proof works for [any finite impartial game](PROOF.md#3-one-pile-and-a-finite-game)
with an extra Nim pile that may be reduced alongside any prescribed
subset of moves. It gives bounds on both sides of the value and
an explicit finite stopping rule. For a fixed path of **any** length
$n$, the lower bound improves to $s-7$, attained at $s=8,n=34$.

For lengths 144 through 2,048, [two computations](periods.txt)
find the same **least additive period of 2,048**. This applies to every
spoke count after the corresponding onset. We make no extrapolation
to longer paths.

The [published Star Kayles conjecture](../star-kayles/STATUS.md)
fixes the spoke count and lengthens the path. This is the reverse
question. The [companion result](../star-kayles/) explains how far
we got on the original.

## Play and check

From this directory, with Python 3.10 or later and no packages needed
for the solvers or tests, run

```sh
python -B twins.py 8 12 16
python -B graph.py 12 0-1 1-2 2-3 3-4 4-5
python -B graph.py 1234567890123456 0-1 1-2 2-0 1-3 --root 1
python -B verify.py --full
python -B replay.py --recheck --negative
```

[graph.py](graph.py) computes a certified period from the finite
graph. It works best on small cores, since each subset of the old
edges gets its own row. The optional `--limit` caps the search.

[verify.py](verify.py) checks all 64 labeled graphs on four vertices
with up to five new leaves, direct play on every subgraph of the
17-edge puzzle component and the complete winning sets through 16
spokes. It cross-checks the first eleven rows of the period table
against the general graph solver and checks the larger table's format
and reported summaries.

[replay.py](replay.py) requires Lean 4.33.1 with Std and the adjacent
[star-kayles](../star-kayles/) directory. It rebuilds from source in a
temporary directory, checks [the axiom reports](lean/Audit.lean) and,
with the options shown, replays the modules through `leanchecker`
and requires an incorrect value at $(8,34)$ to fail.

## Rebuild the large table

Use a 64-bit C++20 compiler. Both programs use standard headers.
Allow roughly 2 GB of memory for the first run and 1 GB for the
second. The second program performs more work.

```sh
c++ -std=c++20 -O3 sweep.cpp -o sweep
c++ -std=c++20 -O3 bylength.cpp -o bylength
./sweep 786432 2048 > first.txt
./bylength 2048 450000 > second.txt
diff -u periods.txt first.txt
diff -u periods.txt second.txt
```

[sweep.cpp](sweep.cpp) runs through spoke counts. The first argument
must be divisible by 16. [bylength.cpp](bylength.cpp) runs through
tail lengths and evaluates every possible split. It takes the arguments
in the opposite order. Check for a zero exit code before using either
file. Both stop on insufficient coverage or exhausted storage.

The [certificate argument](PROOF.md#6-certifying-the-larger-table) and
the [table](periods.txt) are separate from the Lean verification.
See [the scope of each proof](PROOF.md#7-what-the-formal-proofs-cover).
