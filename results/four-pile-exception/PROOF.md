# It worked until 173

## The rule that failed

Four labeled piles contain nonnegative numbers of counters. Choose
any nonempty set of nonempty piles and take one counter from each.
Alternatively, take any positive number of coins from an independent
bank. The last move wins. The bank size is known before play.

There are at most fifteen ways to play on the piles. Call a board
**perfect** here if each of the fifteen choices is the unique winning
move for a different bank size from 0 to 14. For example, 1, 2, 4, 8
works. Two small cases suggested the following guesses.

1. The largest pile on a perfect board must be larger than the
   other three combined.
2. Exactly one pile must be odd.

We proposed these conditions while looking for a converse to a
sufficient rule. Both guesses are false.

* **15, 38, 56, 64** is perfect. The first three piles total 109.
  The last pile has only 64. At 173 counters, this is the unique
  smallest counterexample up to reordering.
* **23, 56, 67, 93** is also perfect. Three piles are odd. At 239
  counters it is the unique smallest counterexample to the parity
  guess up to reordering. It also breaks the first rule.

The examples have [formal proofs](lean/Witness.lean). Section 5
explains the independent exhaustive checks for minimality, a separate
computational result.

## 1. A certificate that fits on one page

Let $g(X)$ be the smallest nonnegative integer missing from the scores
of all pile positions reachable from $X$ in one pile move. This is the
mex or Sprague–Grundy rule. It is well-defined because each move reduces
the total. A terminal position has score zero.

A bank of $b$ coins has score $b$. Playing on either side changes the
score of that side. From unequal scores one can always restore equality
by playing on the higher side, since every smaller value is reachable.
The game ends, so matching scores is precisely the winning-move test.
One can match by raising the smaller side too, if such a move exists.

Here is the score after each of the fifteen choices. A, B, C, D
are the piles in the displayed order. For a given bank size, read
down the appropriate column until you find the bank size and take
one from each indicated pile.

| Take from | 15, 38, 56, 64 | 23, 56, 67, 93 |
|:---|---:|---:|
| A | 0 | 1 |
| B | 14 | 11 |
| AB | 13 | 2 |
| C | 10 | **7** |
| AC | 8 | 10 |
| BC | 3 | 8 |
| ABC | 12 | 3 |
| D | 2 | 14 |
| AD | 4 | 13 |
| BD | 11 | 9 |
| ABD | 1 | 5 |
| CD | **7** | 4 |
| ACD | 9 | 0 |
| BCD | 5 | 6 |
| ABCD | 6 | 12 |

Each column is a permutation of $0,\ldots,14$, so both starting
scores are 15. A bank move cannot win below 15, because the unchanged
piles would still be worth 15. At 15 the second player wins, and above
15 only a reduction to 15 can win. Conversely a score of 15 requires
all fifteen different smaller values at the fifteen available moves.
Thus being perfect is exactly $g(X)=15$.

In particular, with a bank of seven, leave $(15,38,55,63)$ on the
first board and $(23,56,66,93)$ on the second. The formal proof checks
both columns, their distinct entries and both seven-coin answers.
The two columns are also recomputed directly by [Python](rectangle.py) and by the
[offline game](play.html).

## 2. Why the guess looked plausible

For two or three piles, the maximum $2^d-1$ requires the first
pile to be odd and the rest even after sorting, with each new
pile larger than the total before it. On any number of piles these
conditions suffice. If the piles are only assumed to be at least
the earlier total at each step, the parity pattern is necessary and
it forces each inequality to be strict. See the [status note](STATUS.md)
for the sources and conventions.

For the first exception, $38>15$ and $56>15+38$, but $64<109$.
It violates just the last size inequality. The second has several
failures. Dropping the growth hypothesis genuinely changes what
the maximum can look like.

## 3. How Lean checks millions of positions

A direct four-dimensional table works. [The other verification](lean/Audit.lean)
packs the boards into integers so that a single Boolean operation can
check a whole class of positions. One box covers both examples, with

$$
0\le a\le23,\quad 0\le b\le56,\quad 0\le c\le67,\quad 0\le d\le93.
$$

This gives $24\cdot57\cdot68\cdot94=8{,}744{,}256$ positions. A board
occupies bit

$$
(a+1)+25(b+1)+1450(c+1)+100050(d+1).
$$

The four place sizes are 25, 58, 69, 95. Digit zero in each place is
padding. Decrementing an empty pile reaches padding with no borrow.
The padding is always zero in a valid mask.

Take a mask $S$ of boards. Write $F(S)$ for the union of its fifteen
left shifts by the nonempty subset sums of $1,25,1450,100050$.
A valid board has its bit set in $F(S)$ exactly when it can move to
a board in $S$. [Layout](lean/Layout.lean) proves the padding and
rectangular mask properties. [Deltas](lean/Deltas.lean) proves the
equivalence with the actual move relation.

Start with the mask $R_0$ of all valid boards. At step $v$ check
the candidate class $S_v$ by the equations

$$
S_v=R_v\setminus F(S_v),\qquad R_{v+1}=R_v\setminus S_v.
$$

Why does this check work? Inductively, $R_v$ consists of boards of
score at least $v$. Within that set a board has score exactly $v$
if and only if it has no move to score $v$. The self-reference
is harmless. For a board of any given total, all its followers have
smaller totals. Induction on the total proves that every bit of a
candidate satisfying the first equation has the correct meaning.
The second equation gives the induction step for $R$. This is
[Correct](lean/Correct.lean).

[Make](lean/Make.lean) guesses sixteen masks by iteration and emits
literal natural numbers. The iteration limit and the optimized way of
combining shifts play no role in the proof. [Atlas](lean/Atlas.lean)
checks all equations in the kernel with `decide +kernel`.
[Witness](lean/Witness.lean) connects those equalities to the actual
game values. The replay checks axiom reports, runs `leanchecker`
and requires a deliberately wrong score of 14 to fail.

## 4. Every larger number of piles

For a board $X$ of total $h$ and an extra pile of size $n\ge h$,
the two scores for sizes $n$ and $n+1$ are $2g(X)$ and $2g(X)+1$
in some order. To prove this, induct on $h$. Each move $X\to Y$
leaves total at most $n-1$. Playing it with or without taking from
the extra pile gives the entire pair for $g(Y)$ by induction.
Thus all pairs below the pair for $g(X)$ occur, and neither member
of the pair for $g(X)$ has been supplied. Taking only from the new
pile can block at most one of them. Both scores are in the pair,
and consecutive lengths differ because one can move to the other.

If $g(X)=2^d-1$, the larger of the two new scores is $2^{d+1}-1$.
Take $n=h+1$ and choose the larger-scoring extension. Beginning with
the three-odd example, all those original odd piles stay in the
board. This disproves the one-odd condition in every dimension
$d\ge4$.

For the 173-counter example the one-odd phase rule in [Edge](../pile-codes/lean/Edge.lean)
gives the larger score at $h+1$ itself. Thus adjoining 174, then
348, then 696 and continuing by doubling gives maximum scores
31, 63, 127 and so on. The original violation $64<15+38+56$
persists. These extensions disprove the requirement that **each**
pile exceed the preceding total. Their new largest piles do exceed
the rest. The explicit counterexample to the largest-pile-only rule
in this note has four piles.

## 5. Why 173 and 239 are the first totals

Permuting piles preserves the options up to the same relabeling.
Thus the mex is unchanged by induction. The search counts
$0\le a\le b\le c\le d$ once each. Use the stronger candidate test

$$
a\ \text{odd},\quad b,c,d\ \text{even},\quad
b>a,\quad c>a+b,\quad d>a+b+c.
$$

Every failure of either guess on a maximum board is a failure of
this test. Through 239 counters, the **entire list** of maximum
boards failing the test consists of the two boards in Section 1.

| Total at most | Sorted boards | Score 15 | Failures of the test among these maxima |
|---:|---:|---:|---:|
| 173 | 1,761,645 | 37,071 | 1 |
| 239 | 6,202,690 | 134,627 | 2 |

The first 1,722,495 boards have total at most 172. Another 39,150
have total exactly 173. No prior total has an exception. The first
example has just one odd pile, so it is no exception to the parity
guess. The second example is the first such exception.

* [Python](minimum.py) visits boards in increasing order of total.
  It reads smaller scores using the rank
  $a+\binom{b+1}2+\binom{c+2}3+\binom{d+3}4$.
  This ranks the four distinct integers $a,b+1,c+2,d+3$ by largest
  first. For a block of equal piles only the count reduced matters
  for the mex. Decrementing the initial part of a tied block keeps
  the result sorted. A separate partition recurrence checks the
  number of boards at each total. The differences $a,b-a,c-b,d-c$
  have weights $4,3,2,1$ in the total.
* [C++20](forward.cpp) visits boards in increasing lexicographic
  order of $(d,c,b,a)$ with separate contiguous rows for $a$.
  It sends each computed score **forward** to every still-admissible
  larger board obtained by one or more unit increments. The program
  keeps only sorted destinations. Every sorted reduction of a tied
  block reverses one such increment. The bit mask at the destination
  therefore contains exactly the set of legal successor scores when
  that board is processed.

These computations check minimality. The Lean results establish the
examples independently of the exhaustive searches.

### An independent count of boards following the rule

The growth and parity conditions alone give a short cross-check.
Write the four sizes as

$$
a=1+2i,\quad b=a+1+2j,\quad c=a+b+1+2k,\quad
d=a+b+c+1+2l.
$$

Each of $i,j,k,l$ is a nonnegative integer. This representation is
unique and the total is $15+16i+8j+4k+2l$. For each choice of the
first three parameters one can count the allowed values of $l$ by
division. That gives **35,420** boards meeting the rule through 172,
**37,070** through 173 and **134,625** through 239. All these boards
have score 15 by the sufficient rule. Subtracting these counts from
the exhaustive totals for score 15 gives the same exception counts.
In particular, the 1,722,495 boards through 172 include 35,420 that
actually reach all fifteen scores.
