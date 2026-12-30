# It worked until 173

[Play offline](play.html) · [Puzzle](puzzle.png) · [All 15 moves](answer.png) · [Second board](second.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Post](POST.md)

Take one counter from each of any nonempty selection of piles,
or take any positive number of coins from a separate bank.
Last move wins.

There are 15 ways to choose piles on a four-pile board. Suppose
each choice is the unique winning move for a different bank size
from 0 to 14. **Must one pile outweigh the other three?**

![Four piles with 15, 38, 56 and 64 counters. A bank holds seven coins. Which piles do you choose?](puzzle.png)

**No.** The first exception totals 173 counters. All 15 choices
work, even though $64<15+38+56$. At 239 counters a second board
breaks the guess that exactly one pile must be odd.

<details>
<summary>Show the seven-coin answer and every other winning choice</summary>

At seven coins take one from 56 and one from 64. With the second
example take one from 67 alone.

![Fifteen different answers on the 173-counter board. At seven take C and D.](answer.png)
![Fifteen answers on the 239-counter board. At seven take C.](second.png)

</details>

These guesses arose in our own study of slow Moore Nim. See
[prior work and scope](STATUS.md). The [Lean proof](lean/Witness.lean)
verifies both values, both complete answer tables and extensions
to all larger numbers of piles. Two other computations verify
minimality separately. The [explanation](PROOF.md) distinguishes the
different growth and parity statements.

## Reproduction

Python 3.10 or newer with the standard library suffices for the table
and the exhaustive search. Run here with the adjacent `pile-codes`
directory available for the Lean replay. The ZIP includes the four
Lean files that it needs. Lean 4.33.1 with Std and Lean's built-in
elaborator library suffices.

```text
python -B rectangle.py --bank 7
python -B rectangle.py --second
python -B minimum.py 173
python -B verify.py --full
node check-play.cjs
python -B replay.py --recheck --negative
```

The complete verification computes the rectangular game table and all
sorted boards of total at most 239. [The other enumerator](forward.cpp)
requires a C++20 compiler. For example, run `c++ -O2 -std=c++20 forward.cpp -o forward`
and then `./forward`. It reports both thresholds and both witnesses.

Open [play.html](play.html) locally and choose either puzzle.
[The Node test](check-play.cjs) uses simulated controls and checks
all displayed replies for the two boards, plus 42 complete games.
