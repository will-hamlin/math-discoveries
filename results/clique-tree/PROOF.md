# A tree of rooms

**Will Hamlin with OpenAI Codex · 29 December 2026**

Let $T$ be a nonempty finite tree. Give every room $v$ exactly $m\ge1$
seats of different colors. Join every pair of seats in a room. Along
each door of $T$, join like colors. This is the Cartesian product
$T\square K_m$. Even if we use a different perfect matching at each
door, we get the same graph up to relabeling. Pick the colors in one
room and propagate them to its children. A tree has no competing route
to the same room.

In [Oginuma and Shinoda's LinkStones](https://arxiv.org/pdf/2612.31793v1)
the first turn takes one seat. Each later turn takes a nonempty set of
vacant seats. Every one must touch a seat taken **before** this turn by
either player. Whoever moves last wins.

We prove three facts.

* **Play.** Counts in the rooms determine the outcome. Whenever there is
  a winning turn, all winning turns have the same final counts.
* **Pairing.** The second player wins from the start exactly when a
  certain matching of rooms exists. It is unique if it exists.
* **Corridors.** On a path of $n$ rooms the first player wins exactly
  when $n\ge m$ and $n\bmod(m+1)\ne m-1$. We identify every winning seat.

The [formal statements](lean/Audit.lean) include the original adjacency
rule, a test at every reachable position, the matching theorem with
simple paths, the corridor formulas and both plans of the [puzzle](door.png).

## 1. A number for an empty branch

Point the tree away from the room where play began. A room with at least
one stone is *visited*. Visited rooms stay connected. Every empty room
touching them has exactly one visited neighbor, its parent. Two such
neighbors would give a cycle.

Suppose room $v$ holds $k_v>0$ stones. This turn we may take any of its
remaining seats. In each empty child room $w$ we may take any subset of
the $k_v$ seats matching the **old** stones in $v$. We can make these
choices independently in all rooms, provided that something changes.
No seat farther down an empty branch is available yet.

Give each empty branch a score, working back from its leaves. A leaf
scores $m$. If the children's scores are $s_1,\ldots,s_d$, use

$$
F(s_1,\ldots,s_d)=
\min\bigl(\{m\}\cup\{s_i-1:s_i>0\}\bigr).
$$

In words, ignore zeros and subtract one from the smallest remaining
number. If none remain, use $m$. Write $s_w$ for the score at $w$ on
its side of the door to its parent.

For each visited room $v$, compute its **target** $t_v$ by the same rule
using just its still-empty child rooms. No visited neighbor contributes.
Call a position *balanced* if $k_v=t_v$ for every visited room. A target
of zero in a visited room rules out balance.

## 2. Why the numbers win

**Claim.** The player about to move loses precisely at balanced positions.

From a balanced position, suppose a turn enters an empty child $w$ of
$v$. The new count lies between 1 and $k_v$. The target at $w$ after
this turn is still $s_w$, since all its children remain empty. But $s_w$
is zero or exceeds $t_v=k_v$. Either way the new count misses the target.
If no new room is entered, every target stays put and at least one count
increases. Thus no move preserves balance.

In the other direction, perform the following operations as **one turn**.

1. At every visited room $v$, enter each empty child $w$ with
   $1\le s_w\le k_v$. Take exactly $s_w$ of the available seats there.
2. Recompute the targets at the old rooms, ignoring the branches just
   entered. Fill each old room to its new target.

These instructions are legal. After step 1 all remaining positive
branch scores at $v$ exceed $k_v$, so its new target is at least $k_v$.
Every new room has its target count already. If the position started
unbalanced then something changed, since the result is balanced. Each
move uses up at least one seat. Induction on the number of vacancies
proves the claim, including the completely full board.

**Why the counts are forced.** A branch with $1\le s_w\le k_v$ cannot be
left out. Otherwise the final target at $v$ is strictly below $k_v$.
A branch with any other score cannot be entered and reach its own target.
So the set of new rooms is forced, as are all targets after the turn.
Any legal selection of seats with those counts works.

In particular, once the opening is chosen there is just one visited room.
**Opening in a room wins if and only if its score as root is 1.** The
color of that first stone is immaterial.

### Counting winning turns

In a winning position let $b_v$ be the number of available empty seats
and $d_v$ the forced increase at room $v$. In a visited room $b_v=m-k_v$.
At a new room it is its parent's old count. Elsewhere both numbers are
zero. Independence of the choices gives the exact number of winning
turns as $\prod_v \binom{b_v}{d_v}$. This counting corollary and the
runtime observations below are on paper. Lean proves the legal choices
and the forced final counts.

## 3. A test with no stones

Choose disjoint pairs of adjacent rooms, a matching of $T$. Rooms in
these pairs are *covered*, all others *free*. Count **vertices** on a
path, including both ends. The test has two parts.

1. Every simple path of $m$ rooms meets a covered room.
2. From each covered room there is a simple path of $m$ rooms on which
   all the other rooms are free.

At $m=1$ the second condition is automatic and the first requires a
perfect matching, recovering [Theorem 12](https://arxiv.org/pdf/2612.31793v1#page=11).
At $m=2$ every door must touch a covered room, and each covered room
needs a free neighbor.

**Theorem.** The second player wins exactly when such a matching exists.
In that case there is only one.

### Why a second-player win gives a matching

Write $a(v,w)$ for the score at $v$ on its side of edge $vw$, omitting
the branch at $w$. Write $a(v,v)$ for the full score using all neighbors.
Deleting a branch can only increase a score. A score is zero exactly
when some included neighbor sends 1.

Assume the second player wins. No full score is 1. If $a(v,w)=1$,
then $a(v,v)=0$. The neighbor sending 1 to $v$ must be $w$, since
any other such neighbor would have made $a(v,w)=0$. Thus 1 is always
returned by 1. No two neighbors can send 1 to the same room. Pair all
rooms that send one another 1. The covered rooms are exactly those with
full score zero. All free rooms have full score at least 2.

Now ignore the matched partner when at a covered room. From any other
direction a covered room sends zero, since it still sees its partner's 1.
A free room always sends at least 2. Consequently, whenever the score
we are evaluating is positive, the only positive incoming scores are
from free rooms.

Starting at such a room, let $L$ be the maximum number of **further**
free rooms one can visit along a simple path, avoiding the excluded
branch if there is one. The score is $m-L$. Indeed, it is $m$ if
no step to a free room is possible. Otherwise, taking the smallest
positive child score and subtracting one is exactly taking the
longest allowed continuation. This proves the formula by induction.

At a free room the full score is at least 2, hence at most $m-2$
further free rooms are possible. This proves part 1. At a covered room
omit its partner. The outgoing score is 1, so $m-1$ further free rooms
are possible. This proves part 2.

### Why a matching gives a second-player win

Suppose a matching passes both tests. Compute the scores as follows.

* A covered room sends 1 to its partner and zero to every other neighbor.
  Its full score is zero.
* A free room sends $m-L$ using the longest free continuation on its
  side of the door. For the full score use all directions.

These assignments obey the original recursion. At a free room the
positive contributions come just from free neighbors. Part 1 bounds
$L$ by $m-2$, so their scores and its own score are at least 2. At a
covered room, including the partner forces zero. Omitting the partner
leaves a longest free continuation of exactly $m-1$ rooms. Part 2
supplies one, and part 1 forbids a longer one. The resulting score is 1.
For $m=1$ all rooms are covered and the required continuation is empty.

Each directed score is uniquely determined by induction from the leaves
on its side of the edge. Thus these are the real scores. No full score
is 1, so there is no winning opening. Also the pairs must be exactly the
edges carrying 1 both ways. This proves uniqueness.

## 4. Straight corridors

Suppose the opening has $a$ rooms to the left and $b$ to the right,
so $a+b+1=n$. An arm of $d$ empty rooms puts a bound $u(d)$ on the
target at the opening. An absent arm puts the bound $m$. Lengthening
the arm by one decreases the bound by one, except that 0 becomes $m$.
Thus

$$
u(d)=m-(d\bmod(m+1)),\qquad t=\min(u(a),u(b)).
$$

The opening wins when $t=1$. At least one arm length must be congruent
to $m-1$ modulo $m+1$, and neither can be congruent to $m$. If the
first condition holds, the forbidden other arm occurs precisely for
$n\equiv m-1\pmod{m+1}$.

So discard those widths. At every other width, count $m$ rooms from
either end, then every $(m+1)$st room. These are all the winning starts,
with any seat color. There is at least one precisely when $n\ge m$.
For example, with four seats per room the winning room numbers are
4 at length 7, none at length 8, and 1, 4, 6, 9 at length 9.

## 5. Cost

Compute all child-to-parent scores once from the leaves inward. On the
outward pass, store the two smallest incoming contributions at each room,
counting ties and padding with $m$. To omit one neighbor use the smallest
unless the omitted contribution is a minimum, in which case use the
second. Each door takes a constant number of operations. This gives all
opening scores in linear time and space.

With counts given, a later turn takes one inward pass and one pass to
determine the new counts. Storing, choosing or writing the actual seats
and computing large binomial coefficients carry their own costs.
The [implementation](rooms.py) uses integer bit sets for the labels.
