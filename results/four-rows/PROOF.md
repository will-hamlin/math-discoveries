# Why the five-column rule works

[Statement and commands](README.md) · [Illustrated note](note.pdf) · [Formal statements](lean/Audit.lean)

This is the independent strategy proof for two fixed choices. The
[automaton proof](SCAN.md) classifies **every** opening and every
subsequent legal position.

## The result

Write $n$ for the width of the four-row board. A is the second square
of the first row. B is the fourth square of the second row. Count from
the top left, starting at 1.

* For $n=1,2$ the second player wins.
* For $n\ge3$, A wins exactly when the remainder of $n$ modulo 5 is
  0, 3 or 4.
* For $n\ge4$, B wins exactly when the remainder is 1, 2 or 4.

Consequently two fixed coordinates cover every first-player win. One
cannot suffice. At width three the only winning squares are A and its
reflection in the horizontal midline. At width six the opponent can
answer either by taking both horizontal neighbors and force a win.
[Minimum.lean](lean/Minimum.lean) proves these small claims.

The proof uses a finite list of positions, each of which can stand for
infinitely many boards. The list is closed under an attack and a suitable
response. We prove all the positions lose for the player to move by
induction on the number of empty cells. In particular, seeing the same
pattern a second time does not count as a proof by itself.

## The short boards

On a single column the second player pairs rows 1 and 2, and rows 3
and 4. Respond by filling the partner of the opening. The two remaining
squares then go in order, one to each player.

With two columns, use symmetry to put the opening in the first column
and one of the top two rows. After an opening in row 2, take row 3 of
the same column. The only empty squares still out of reach are rows 1
and 4 in column 2. Every move exposes an isolated square.

After a corner opening, complete the first row. The opponent must take
one or both squares in row 2. If both go, take either square in row 3.
If one goes, take the other together with the square directly below the
one just taken. In both cases every available square now exposes the
last hidden square. The next player gives away a spare, as explained
below. [Short.lean](lean/Short.lean) checks all orientations.

## What matters in a position

After the opening, each empty square is either **marked** (playable now)
or **hidden** (out of reach). Let $B$ and $W$ be the two sets. Occupied
squares have no further role once we know these sets. Write $N(M)$ for
the union of all side-neighbors of the squares in $M$. Taking a nonempty
subset $M$ of $B$ exposes $X=W\cap N(M)$. The new sets are

$$
W'=W\setminus X,\qquad B'=(B\setminus M)\cup X.
$$

This formula disallows taking a newly exposed square on the same turn.
[Board.lean](lean/Board.lean) proves that it implements exactly the
side-adjacency rule on the set of occupied squares.

Three observations shorten the calculation.

1. **Spare.** A marked square with no hidden neighbor guarantees a win.
   Imagine removing it while keeping the turn. If the resulting position
   loses, take just the spare. If it wins, combine the spare with a winning
   move there. The spare created no new marks, so this is legal.
2. **Trap.** A hidden square with no hidden neighbor is dangerous to expose.
   Whoever exposes it leaves a spare. Delete such a square and every
   mark touching it, even a mark touching other hidden squares too.
   All moves using a deleted mark lose immediately. All other moves
   have the same effect on the remaining game, and the trap stays
   isolated. Induction proves the deletion preserves the winner.
3. **Leaf.** Suppose a hidden square $u$ has exactly one empty neighbor
   $v$, also hidden. Delete both. Until a move exposes $v$, moves
   correspond exactly. When it does, $u$ becomes an isolated hidden
   trap whose only neighboring mark is $v$. Apply the preceding rule.
   This proves the reduction by induction. We never delete a leaf pair
   when an external mark might touch either square.

See [Play](lean/Play.lean), [Trim](lean/Trim.lean) and
[Leaf](lean/Leaf.lean) for the arguments used by the kernel.

## An example small enough to play

The first line of [the Python patterns](patterns.txt) is `33 244 0`.
Read one hexadecimal digit per column from right to left, with bit 1
at the top of each column. Dots are hidden, letters are marked and
dashes are absent.

```text
. . -
. . c
a b -
- - -
```

The marks $b$ and $c$ touch the same single hidden square. Taking just
one of them gives away the other as a spare, whether or not $a$ goes
too. That disposes of four of the seven attacks.

| The attack | The reply |
| --- | --- |
| All three marks | Take the newly marked square above $b$. |
| Just $b$ and $c$ | Take $a$ and the newly marked square above $b$. |
| Just $a$ | Take $b$, $c$ and the newly marked square above $a$. |

In each case every remaining mark touches an isolated hidden square.
These replies are exactly `20 24 242` on the first line of
[the reply file](replies.txt).

## Combining positions

Independent losing games can be joined. Against a move in several
parts, play a winning response in each affected part simultaneously.
Induct on the remaining cells. We need a little more because a mark
can reach hidden squares in two different parts.

A pattern records $W$, $B$ and a subset $E$ of hidden squares called
**ports**. Here is the precise condition we prove, called
[robustness](lean/Robust.lean).

* Put the pattern next to an arbitrary outside position. Local marks
  cannot touch outside hidden squares, and no hidden square has a hidden
  neighbor across the boundary. Edges between marks are immaterial.
* Allow additional marks. Each touches at least one local hidden square,
  and all its local hidden neighbors lie in $E$. What it touches outside
  is unrestricted. A mark with no local contact belongs to the outside.
* If the outside game alone, excluding the additional marks, loses, the
  entire position must lose.

A pattern with no marks and no ports satisfies this condition. A group
of isolated hidden traps with ports does too. A move using any of its
additional marks gives away a spare.

For a split, put the marks touching both pieces aside. Prove the first
piece robust at all their endpoints in it and at its inherited ports.
The second piece needs only its own inherited ports. Attach the second
piece to the outside first, including any extra marks touching just that
piece. Then attach the first piece, including all the marks put aside
and any other extra marks that touch it. The definition of robustness
allows their arbitrary effects outside the first piece.
[Glue.lean](lean/Glue.lean) proves the composition rule.

## What one table entry proves

Assume robustness is known for every pattern on every smaller extension,
counting **all** vacancies, including the outside and the additional
marks. Start with a losing outside.

If an attack touches only the outside, answer it there. Such an answer
exists since the outside was losing. The pattern is unchanged, and the
induction hypothesis applies to the smaller board.

Otherwise let $M$ be the local marks taken and $P\subseteq E$ the local
contacts of the additional marks taken. At least one of $M,P$ is
nonempty. Use the previous update with $X=(W\cap N(M))\cup P$. The
table checks all these attacks, even choices of $P$ that cannot actually
occur for a particular outside. A local spare is a genuine spare because
local marks have no hidden neighbors outside.

For every other attack the table supplies a nonempty reply using just
the new local set of marks. After this reply, the remaining local position
reduces to known patterns with ports restricted to surviving hidden
squares. The outside may have changed arbitrarily. In particular,
additional marks with no remaining local contact now belong to it.

If this new outside loses, the local reply suffices. If it wins, add a
winning outside move to the local reply **on the same turn**. This is
legal. The local reply exposed no outside square. Every released mark
was already playable, and every local square it would expose is being
exposed by the local reply anyway. Thus the combined move has exactly
the required effects and leaves a losing outside. Apply the induction
hypothesis and the reduction rules. This proves robustness on the
larger position. With the outside empty, robustness implies an ordinary
loss.

The Lean induction uses the integer whose set bits are all vacant cells
as its decreasing bound. Removing a nonempty subset strictly decreases
that integer. The proof therefore needs no termination assumption about
the pattern references.

## Why finitely many lengths suffice

A growing right end means that we may append any number of blocks of
five full hidden columns. The finite table has to establish this claim,
including the first block.

For each growing pattern we either check the base case with room to
spare, or check the base case separately and append five columns for
the growing case. A growing sample has no playable square in its final
column, and no attack can make one there. Consequently neither player
can reach beyond the sample in these two turns. Spares are detected
correctly as well. Beyond the end all new squares have vertical
neighbors, so none is an isolated trap.

Each reduction checks its own boundary condition. In a split, one
piece keeps the new columns and the other has no contact with them.
A leaf or trap reduction cannot depend on the missing columns.
A reference to another pattern checks the exact translation and the
number of extra blocks. If further growth is required, the two growing
ends must coincide. These are the hypotheses of the transport lemmas
in [Shift](lean/Shift.lean), [Pad](lean/Pad.lean), [Lift](lean/Lift.lean)
and [Extend](lean/Extend.lean). They prove the table works for every
extension. There is no assumption that arbitrary game positions repeat
after five columns.

## Applying the induction to A and B

Here $k$ runs over all nonnegative integers. A winning reply listed in
the last column proves the named opening loses. Rows without such a
reply are certified losses for the player facing that opening.

| Opening | Width | Winning side | Second player's winning move |
| --- | --- | --- | --- |
| A | 3 or $8+5k$ | First | |
| A | $4+5k$ or $5+5k$ | First | |
| A | $6+5k$ | Second | Both horizontal neighbors of A |
| A | $7+5k$ | Second | The top left corner |
| B | 4 or $9+5k$ | First | |
| B | 5 or $10+5k$ | Second | Directly below B |
| B | $6+5k$ or $7+5k$ | First | |
| B | $8+5k$ | Second | Immediately to the right of B |

[FourRows.lean](lean/FourRows.lean) checks the exact starting positions,
the replies above and the five residue classes.

## Two independent certificates

The [Lean data](lean/strategy.txt) give 240 oriented patterns, 119
fixed and 121 extensible on the right. Of the latter, 67 need a separate
short case. This gives 307 samples. Of 20,485 nonempty choices of
$(M,P)$, 12,316 give away a spare. The remaining 8,169 have explicit
replies. [Verify.lean](lean/Verify.lean) proves coverage by splitting
one bit at a time, and [Reduction.lean](lean/Reduction.lean) checks
the proof after a reply. [Replay.lean](lean/Replay.lean) reads the data
and constructs proof terms. The kernel checks every term. No search
code, external solver or native evaluation axiom is used in the proof.
See [the file format](FORMAT.md).

The [Python proof](verify.py) uses a different list. It permits both
reflections, and either full hidden end without ports may grow in
blocks of five. It checks zero and five extra columns independently on
each such end. On the extended samples it protects the outermost full
column through every exchange, reduction and lookup. This column stays
in one hidden component. If that component is still active, the matching
pattern must permit further growth at the same end.

Python also allows a port implicitly wherever a dedicated mark touches
only that hidden square. If an additional mark exposes it while the
dedicated mark stays behind, the latter becomes a spare. If both marks
go, the exposure was already counted. As long as the square stays
hidden its dedicated mark remains available. A split keeps the two
together. The leaf check excludes such contacts.

The 108 Python patterns give 211 samples. Counting coincident exposures
only once leaves 16,391 attacks. Of these, 9,095 give away a spare and
7,296 require a listed reply. The checker also verifies the opening and
response families, and solves widths one through four directly.
Neither certificate assumes the validity of the other.
