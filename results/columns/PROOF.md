# Solving a strip by reading the columns

[Results](README.md) · [Rules in Lean](lean/Game.lean) · [Table format](#5-reproducing-and-checking-the-calculations) · [Python proof checker](verify.py)

Fix a connected simple graph $H$ on $h$ sites. A column is a copy of
$H$, and ordinary horizontal edges join equal sites in consecutive
columns. Encode the occupied sites in column $j$ as $x_j$, a subset
of the $h$ sites. The low bit represents row 1. In a position with
at least one stone, let $N(x)$ be the union of the neighborhoods in
$H$ of sites in $x$, and take $x_0=x_{n+1}=\varnothing$.

A move replaces $x$ by a different word $y$ of the same length with

$$
x_j \subseteq y_j \subseteq x_{j-1}\cup x_j\cup N(x_j)\cup x_{j+1}
\qquad (1\le j\le n).
$$

The right side refers only to the old word. The [vertex theorem](lean/Game.lean)
proves this equivalent to asking, for each new stone, for an occupied
neighbor at the start of the turn.

## 1. The criterion

We only need words with at least one occupied column, where the
occupied columns form an interval and any two successive columns
in this interval have an occupied row in common. Call these words
admissible. A one-stone start is admissible. A move can only expand
the interval by one column at each end, and any such expansion must
share an old occupied row with the old endpoint. Other overlaps persist.
Thus moves preserve admissibility. There is no need to assume the
converse of reachability.

A table has a start state 0, a transition $T(q,x)$ for each state
and each column, and an acceptance bit $f(q)$. Run it left to right
on a whole word. Call accepted words marked. We check

$$
x \text{ is marked}\quad\Longleftrightarrow\quad
\text{no legal move from }x\text{ ends at a marked word}.
$$

This is sufficient. Every move decreases the number of vacant sites.
Induction gives exactly the normal-play losing positions, including
a full board when there is no move. A winning reply is exactly a
legal turn ending at a marked word. See [Interval](lean/Interval.lean)
and [Audit](lean/Audit.lean).

## 2. A finite test for all widths

To check the equivalence for words of unbounded length, run a second
machine. It keeps the last old column $p$, the table state $q$ on the
old prefix, and a set $R$ of pairs $(i,k)$. Before the first occupied
column use a sentinel for $p$, interpreted as empty for neighbor tests.
After the occupied interval, $p=0$ and only zeros may follow.

**Meaning of a pair.** An alternative prefix has already added at
least one stone. The resulting state is $i$. All its added stones have
old neighbors except possibly the ones in rows $k$ of the last column.
Those rows must occur in the next *old* column for this alternative
to be legal. This interpretation includes all alternatives.

Start with the sentinel, 0 and the empty set. On reading old column
$x$, use these rules.

1. For each $(i,k)\in R$ with $k\subseteq x$, take all $y\supseteq x$.
2. From $i=q$, take all **strict** supersets $y\supsetneq x$.
   These are exactly the alternatives that first differ here.
3. In both cases put the following pair into the new set.

$$
\left(T(i,y),\,y\setminus(p\cup x\cup N(x))\right).
$$

Advance the unmodified run to $T(q,x)$ and remember $x$ as the
previous column, retaining the sentinel for leading blanks.
The formula tests every newly needed neighbor except the one to the
right. By induction, the stated meaning of $R$ holds after every
prefix. The [formal transition proof](lean/Detector.lean) encodes
$(i,k)$ as $2^hi+k$. Order and duplicates have no effect.

The board may end after any nonempty admissible prefix, including
trailing blanks. A marked successor then exists exactly when some
$(i,0)\in R$ has $f(i)=1$. Check that this answer and $f(q)$ differ.
Also check that **each** admissible next letter leads to another
stored state. This gives an induction on arbitrary words. The complete
test is finite because the range of $(p,q,R)$ is finite.

[Replay](lean/Replay.lean) reads the proposed automata, constructs
finite lists of test cases, and emits proofs of the local equalities by
reflexivity. [Invariant](lean/Invariant.lean) derives the criterion from
those equalities and the starting state. Each shape file also checks
the exact graph against the table header. A parser error, a hash
collision or a mistaken guess cannot substitute for one of the required
proofs. [Flips](lean/Flips.lean) states the four neighbor arrays directly.

## 3. The initial winner and individual openings

Let $q_n$ be the state after $n$ blank columns and $U_n$ the set of
states after $n$ columns containing a single stone in total. Start with
$(q_0,U_0)=(0,\varnothing)$. Use the deterministic update

$$
q_{n+1}=T(q_n,0),\qquad
U_{n+1}=\{T(i,0):i\in U_n\}\cup
\{T(q_n,2^r):0\le r<h\}.
$$

The first player wins if some state of $U_n$ accepts. Once the same
pair repeats, all future answers repeat. The [opening lemma](lean/Openings.lean)
proves the interpretation. The [period lemma](lean/Period.lean) uses
one equality and a finite check of the formulas in the [table](README.md).

For an individual opening let $x,y$ be its distances in columns from
the left and right ends. The last two entries of each row below give
$c,p$ such that we may replace each distance $u\ge c$ by
$c+((u-c)\bmod p)$, leaving shorter distances alone. This follows by
checking periodicity on blanks starting at state 0, then again after each
possible reduced left distance and row. The certificates are sufficient
bounds. Some of the answers simplify further.

| Name | Automaton states | Repeated pair at lengths | $c$ | $p$ |
| --- | ---: | ---: | ---: | ---: |
| Line1 | 5 | 2, 4 | 1 | 2 |
| Line2 | 13 | 3, 6 | 1 | 3 |
| Line3 | 32 | 5, 7 | 3 | 2 |
| Triangle | 24 | 4, 8 | 1 | 4 |
| Line4 | 103 | 5, 10 | 1 | 5 |
| Square | 53 | 5, 10 | 1 | 5 |
| Star | 65 | 3, 5 | 3 | 2 |
| Paw | 161 | 11, 18 | 4 | 7 |
| Diamond | 101 | 13, 20 | 4 | 7 |
| Complete | 41 | 5, 10 | 1 | 5 |
| Pentagon | 123 | 3, 9 | 1 | 6 |
| Fan | 1355 | 25, 42 | 5 | 17 |

In [SameStarts](lean/SameStarts.lean) reducing the clipped counts
modulo 3 shows that the two-site and pentagonal opening maps coincide.
Only the pairs $(0,1),(1,0),(1,1)$ work.

## 4. The four boards

For $n\ge4$ board A always favors the first player. Boards B and D
favor the second exactly at $n\equiv 3\bmod 5$. Board C favors the
second exactly at $n\equiv 3\bmod 7$. Thus three flips require the first
congruence and the failure of the second. In a block of 35 widths the
first congruence gives $3,8,13,18,23,28,33$ and the second removes 3.
For $n=1,2,3$ the lists of winning players in order are respectively
$(2,1,1,2)$, $(2,2,2,2)$ and $(1,2,2,2)$, with no triple change.
[Flips](lean/Flips.lean) checks the pattern and rules out the
opposite alternation at every width.

At $n=8$ we apply the one-stone test to all 32 cells on each board.
[StartList](lean/StartList.lean) proves the enumeration exact. As an
example of a later move, after opening at the top left of board C,
the sole winning reply takes rows 2 and 4 in the first column.

## 5. Reproducing and checking the calculations

The header of each plain-text table, for example [Diamond](tables/Diamond.txt),
lists the neighbor masks in row order. Later lines list the transitions
for masks $0,\ldots,2^h-1$ and then the acceptance bit. Number these
lines from 0 after the header.

[discover.py](discover.py) solves finite instances using shared suffix
trees. It merges prefixes when all continuations through a chosen
depth agree. This is a heuristic. The subsequent verification makes no
assumption about the sample depth, the merging, or the generation
software. A failed guess must be discarded.

[verify.py](verify.py) checks the criterion a second way. It delays
one letter until **both** old neighbors are known, then propagates only
states of legal alternatives. It stores no pending requirements. It
drops a rejecting self-loop state because no continuation can accept
from it. End the word with a virtual empty neighbor. This yields 47,796
reachable cases and 862,420 allowed transitions across the twelve checks.
The same program enumerates all labeled connected simple graphs with
one through four sites. There are 44, and each matches precisely one of
the ten small representatives after permuting the labels.

For fixed $H$ the table evaluates a board in linear time in its length.
[columns.py](columns.py) also counts winning turns. For each state keep
a bit recording whether the move has already added a stone. Iterate all
allowed local additions, adding the path counts of incoming states.
Each legal turn has one sequence of local additions, so this counts it
once. Keep the cheapest predecessor at the same time, charging one for
each added stone. At the end use accepting states with the bit set.
Each later choice only depends on the old board and that state, so
retaining the cheapest predecessor suffices. Counts can grow in bit length.

The graph census, performance analysis and Python implementation are
outside the Lean statements. The exhaustive small-board comparison
constructs the move graph from individual vertices and checks the
outcome, number of winning moves and size of a cheapest winning move.
