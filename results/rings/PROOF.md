# Why the winners repeat

[Rules and results](README.md) · [Illustrated version](note.pdf) · [Formal statements](lean/Audit.lean)

Fix $m\ge1$ seats per room. Call a position **losing** when the player
about to move loses with perfect play. The first player wins exactly
when the single opening stone leaves a losing position. Play is finite
because each turn takes at least one new seat.

We will store two lists of pairs of sets. The two lists determine the
next list. The key observation is that they also determine the previous
one. That second fact removes the possibility of a nonrepeating lead-in.

## Keep the two ends

After the opening, the occupied rooms form a single arc. A new room can
only be entered through one of its ends. Let $d$ be the number of rooms
in the empty gap. All empty seats in occupied rooms are available,
since each room is a clique.

When $d=0$, a player facing any vacancy can take everything. Only the
full board loses. When $d>0$, write $A,B$ for the sets of occupied
colors at the two ends bordering the gap. They can refer to the same
room if only one room is occupied. Let $M$ be the set of all colors.

Every occupied room strictly inside the arc must be full in a losing
position. In fact, taking one empty seat there makes no new seat
available. If playing it alone leaves a loss, do so. Otherwise combine
it with the winning reply to that move. All seats in the combined move
were available before the turn. Either way the original player wins.

For **distinct** ends, let $F_d$ be the list of pairs giving losing
positions with all interior rooms full. Set $F_0=\{(M,M)\}$. We work
on the whole set $T$ of ordered pairs of nonempty subsets of $M$.
The test will only be used on actual positions. In particular, there
is no need to assume every abstract pair occurs on a short ring.

### When can we enter the gap and win?

At $d=1$, there is only one room to enter. It can be filled precisely
when $A\cup B=M$. All other rooms can be filled on the same move.

For $d\ge2$, the following are exactly the ways to leave a loss
while entering at least one room.

| New rooms | Required pair $(X,Y)$ | Condition |
| --- | --- | --- |
| Left only | $F_{d-1}$ | $X\subseteq A,\ B\subseteq Y$ |
| Right only | $F_{d-1}$ | $A\subseteq X,\ Y\subseteq B$ |
| Both | $F_{d-2}$ | $X\subseteq A,\ Y\subseteq B$ |

Indeed, a newly entered room can take only colors already occupied at
its old neighbor. An end that stays put can gain any colors. Fill all
rooms becoming interior. When $d=2$ and both rooms are entered, the
condition with $F_0$ just says both must be filled. The same table
works if the ends were a single room. Entering on one side then makes
the old room the other end. This is why the test uses the sets
**before** any extra seats are taken.

### When can we stay put and win?

Let $V_d$ consist of the pairs for which no row applies, using the
union test at $d=1$ and $V_0=T$. Order pairs by inclusion in **both**
coordinates. Then

$$
F_d=\operatorname{Max} V_d .
$$

Every eligible pair lies below a maximal one by finiteness. We can
raise the two ends to any such pair while filling interior vacancies.
A strict increase is a legal move, as is filling any interior vacancy.
Conversely a maximal eligible pair with full interior cannot move to
another such pair. Entering the gap cannot leave a loss by eligibility.
These statements give the losing positions by induction on $d$ and,
for moves at fixed $d$, on the number of vacant seats.

If there is just one occupied room, restrict $V_d$ to pairs $(A,A)$
**before** taking maximal elements. Both names refer to one and the
same set. Permuting colors preserves every test, so the size of $A$
is the only question. If there is any eligible size at all, exactly
the largest one loses. The opening wins precisely when this size is
one at $d=n-1$. At $n=1$ this gives a win only for $m=1$.

[Gap](lean/Gap.lean), [Cut](lean/Cut.lean), [Extend](lean/Extend.lean)
and [Reduction](lean/Reduction.lean) relate the table to the actual
moves. [Solution](lean/Solution.lean) proves the test, including its
constructive use in selecting a winning successor. [Uniform](lean/Uniform.lean)
proves the symmetry needed for the opening.

## Turn the rule backwards

Say two pairs *cross* if one set grows and the other shrinks, allowing
equality, in either orientation. This is the relation used in the first
two rows of the table. Write $D(B)$ for the pairs in $T$ crossing no
member of a list $B$. Let $\uparrow A$ include all pairs above some
member of $A$, with equality allowed. Define $\downarrow C$ similarly.

An allowed state $(A,B)$ consists of two antichains (no two different
members of either list are comparable), with no crossing between them.
One step sends $(A,B)$ to $(B,C)$ where

$$
C=\operatorname{Max}\bigl(D(B)\setminus{\uparrow A}\bigr).
$$

The new state is allowed. For $x\in D(B)$, exactly one of these holds.

* $x$ lies above a member of $A$.
* $x$ lies below a member of $C$.

They cannot both hold, since that member of $C$ would have been
excluded. If the first fails, some maximal survivor lies above $x$,
giving the second. Since $A\subseteq D(B)$ is an antichain we recover

$$
A=\operatorname{Min}\bigl(D(B)\setminus{\downarrow C}\bigr).
$$

Thus the update is injective on a finite set of states. Every starting
state returns to itself after a positive number of steps.

### The starting lists

Use $F_0=\{(M,M)\}$ and take $F_{-1}$ to be the ordered partitions
of $M$ into two nonempty disjoint sets. The latter list is empty for
$m=1$. These two lists form an allowed state. Crossing with the full
pair excludes pairs with one set full. Of the remaining pairs, those
above a partition are exactly those covering $M$. Indeed if
$A\cup B=M$ with $A$ proper, the partition $(A,M\setminus A)$ lies
below $(A,B)$. This is precisely the one-room gap test.

Starting with $(F_{-1},F_0)$, successive updates therefore give
$(F_0,F_1),(F_1,F_2),\ldots$ as required. On return, the full pair
is again eligible and dominates everything, including the diagonal.
So the answer at gap zero repeats too. This proves pure periodicity
from $n=1$ for every fixed $m$, with no initial exceptions.

See [Pairs](lean/Pairs.lean), [Reverse](lean/Reverse.lean),
[Seed](lean/Seed.lean) and [Cycle](lean/Cycle.lean).

## The last three games

Go backwards from the starting lists.

* $F_{-1}$ consists of disjoint pairs. No nonempty diagonal pair
  lies below one, so there is no eligible opening there.
* $F_{-2}$ is empty. In the inverse rule the full pair dominates
  everything, leaving nothing to minimize.
* $F_{-3}$ contains every pair of identical singletons. None is
  below a disjoint partition, none is excluded by the empty list,
  and no smaller pair of nonempty sets exists.

Every eligible pair lies below a maximal eligible one. Thus the
first two bullets indeed exclude opening wins, even though we use
the diagonal restriction before maximizing. In the third bullet the
singleton already is maximal among all eligible pairs, so the
opening wins.

Take any sufficiently large return time $L$. Since gap $d$ means
$n=d+1$ at the opening, the winners at $L-2,L-1,L$ are respectively
Player 1, Player 2, Player 2. Every eventual period $p>0$ also holds
from the beginning, by shifting any proposed comparison forward by
a large multiple of a known pure period. Choose $L$ a common multiple
of $p$ and a return time. The three winners force $p\ge3$ and transfer
to $p-2,p-1,p$.

### How many rooms can a win take?

In every losing position with gap $d$, each end has at least $m-d$
occupied colors. This is immediate for gap zero. At gap one, an
uncovered color exists, and both ends can be enlarged to all colors
except that one. Maximality forces those sizes.

Now suppose $d\ge2$ and an end has fewer than $m-d$ colors. Add one
color there, changing both names if the ends coincide. Each changed
set still has at most $m-d$ colors. By induction an entry through a
changed end would need at least $m-d+1$ colors to leave a loss, or
$m-d+2$ if both ends enter. For a move leaving a changed end in
place, enlarging that set only makes the corresponding containment
harder. Thus the larger pair is still eligible, a contradiction.

At the opening $d=n-1$ and there is just one occupied color. A win
therefore requires $n\ge m$. Applied at $p-2$ this proves **every
positive period is at least $m+2$**. See [Bound](lean/Bound.lean)
and [Return](lean/Return.lean).

## Checking finite answers

### The formal calculation

The Lean proof keeps the labeled pairs. [Axes](lean/Axes.lean),
[Closure](lean/Closure.lean), [Words](lean/Words.lean) and
[Masks](lean/Masks.lean) represent sets of pairs by bits and prove
the effect of propagating each bit along each coordinate.
[Core](lean/Core.lean) and [Tape](lean/Tape.lean) prove that the
computed states and winners agree with the game. [Least](lean/Least.lean)
checks that every smaller positive shift changes a winner. For the
longer runs, [Chunks](lean/Chunks.lean) divides the calculation into
equalities checked by the kernel. These proofs give the shortest
periods through ten seats. The [puzzle](lean/SevenRooms.lean) and
[reply count](lean/Replies.lean) refer directly to the seven-room game.

### Compressing the colors

Two ordered pairs are equivalent under a simultaneous permutation
of the colors precisely when their triples

$$
(a,b,c)=(|A|,|B|,|A\cap B|)
$$

agree. These numbers give the sizes of all four possible membership
classes. A pair of this type can grow to type $(x,y,z)$ precisely when

$$
a\le x,\qquad b\le y,\qquad c\le z,\qquad a+b-c\le x+y-z.
$$

Sizes of the two sets, their intersection and their union cannot
decrease. For sufficiency keep the shared colors shared. Keep as
many colors as possible in each of the two exclusive classes. The
number forced from those classes into the intersection is

$$
\max(0,a-c-x+z)+\max(0,b-c-y+z).
$$

It is at most $z-c$ by the four inequalities, considering which
terms are positive. Fill the remaining deficits from unused colors.
The target union has size at most $m$, so there are enough. To
reverse one containment simply complement that coordinate in both
pairs, for example $(a,b,c)\mapsto(a,m-b,a-c)$ on the right.

The function `realize` in [rings.py](rings.py) sums over how many
exclusive colors stay exclusive on each side. For each choice it
counts the ways to pick them and to fill the three deficits from
the unused colors, using binomial coefficients. These choices are
disjoint and exhaust the target pairs. At a given target type and
choice of entered rooms the move size is fixed. This also lets the
solver return an example of a smallest winning move. Every final
position describes exactly one move, the set of newly taken seats.

### Large periods

The C++ programs also identify pairs that exchange the two ends.
This is valid because the seed lists and update are symmetric.
[search.cpp](search.cpp) constructs the relations by the inequalities,
searches for a return, records the winners and removes any redundant
repetitions. [periods.cpp](periods.cpp) builds its own relations by
moving one color at a time between membership classes. All admissible
inclusions can be decomposed into such changes. It checks the full
state at each proposed return, rules out earlier returns, counts wins,
and tests the shortest period separately. Its memory requirement for
this last test is bounded by a short sample of early winners.

For a word repeating every $P$ steps, the shifts preserving the word
form a subgroup modulo $P$. Hence the shortest period divides $P$.
Equivalently, subtract smaller periods from larger ones and use
Euclid's algorithm. If the shortest period is proper, some shift
$P/q$ for a prime divisor $q$ of $P$ must work. A single mismatch
at each such shift rules this out.

At 23 seats there are 1,354 unordered types. With $P=1{,}048{,}019{,}148$
the separate checker finds the following mismatches. In each row
the game at the smaller room count favors Player 2, the other Player 1.

| Prime $q$ | Shift $P/q$ | Smaller room count | Larger room count |
| ---: | ---: | ---: | ---: |
| 2 | 524,009,574 | 5 | 524,009,579 |
| 3 | 349,339,716 | 19 | 349,339,735 |
| 11 | 95,274,468 | 1 | 95,274,469 |
| 10,891 | 96,228 | 33 | 96,261 |

The win count gives an even shorter check once the return and count
are known. Any number of identical repetitions must divide both $P$
and the number of wins, $94{,}497{,}950$. Their greatest common divisor
is 2, and the first row rules out two repetitions. Neither this
arithmetic nor the mismatch table alone establishes the initial
return. The [reproduction commands](README.md#play-and-verify) run the
calculations. The numerical results above ten seats are computational
and have no Lean certificate.
