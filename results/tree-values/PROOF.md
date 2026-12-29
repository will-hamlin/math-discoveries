# Move one leaf

**Result.** Every nonnegative integer is the value of an unopened
LinkStones tree of diameter at most four. At diameter at most three
the only possible values are 0, 1 and 2. The two ten-dot boards in
[the puzzle](puzzle.png) are the first example of a family with a
unique winning opening at every size in the family.

The game and the question of computing values come from
[Oginuma and Shinoda, §6](https://arxiv.org/pdf/2612.31793v1#page=12).
The diameter threshold, the size question and the two-board puzzle
are our formulations. See the [search record](STATUS.md).

## 1. Why equal numbers win

On a finite connected simple graph, start with one stone anywhere.
Each later move places stones on any nonempty subset of vacant dots
adjacent to stones already on the board at the start of that turn.
Stones belong to neither player. The last move wins.

Assign a number to each position. For a finished board use zero. For
any other position, list the numbers after each legal move and take
the first whole number missing, counting from zero. This operation
is called mex. For example, a list of 0, 1, 1, 9 gives 2. The value
of a blank board uses the one-dot rule. Its **opening scores** are
the values left by the individual first moves.

Play two such boards side by side. Each turn plays on exactly one
board, and the first move on **each** board is a single dot. The
player to move loses with best play exactly when the two numbers
agree. Indeed, a move always changes the number on that side.
From unequal numbers one can move on the larger side to the smaller
number because every smaller number occurs in its move list. Keep
restoring equality. Each turn uses a dot, and the final pair is 0, 0.
This proves the rule directly, including positions with unopened boards.

## 2. Two useful tests

After the opening, call a vacancy **available** if it is next to a
stone, and **hidden** otherwise. An available dot is **free** if it
has no hidden neighbor. The other available dots are **busy**.
Let $V,F,H$ count vacancies, free dots and hidden dots respectively.
Write $g$ for the current value.

**Bounds.** We have $F\le g\le V$. The upper bound follows by
induction since each option has fewer vacancies. A move using
only free dots exposes nothing. Every reply to such a move could
have been included in it. Its resulting value is therefore strictly
smaller than $g$. Otherwise it would equal $g$ or admit a reply of
value $g$, both impossible. Unplayed free dots stay free, so we
can make $F$ successive strict decreases.

**When the lower bound is exact.** Choose any set $A$ of $s$ free
dots. Then $g=s$ exactly when every move using a dot outside $A$
leaves a number greater than $s$.

* Suppose all such moves leave larger numbers. After a move confined
  to $A$, the same condition holds for the remaining dots of $A$,
  since any further move could be combined with that first one.
  Induction gives scores $0,\ldots,s-1$ from moves inside $A$.
  The assertion also holds for $s=0$.
* Conversely, suppose an outside move leaves a number $z\le s$.
  If $z=s$ then $g>s$ by mex and the lower bound. If $z<s$ the move
  must use at least one member of $A$, since untouched free dots
  stay free. Play that member by itself. The rest of the move is
  still legal, uses an outside dot and leads to $z\le s-1$.
  Induction gives a number above $s-1$ after this single free move.
  The original number was strictly larger still.

**When the upper bound is exact.** If every hidden dot has an
available neighbor and $F\ge H$, then $g=V$. Edges between hidden
dots are allowed. To see this, fix $H\le z<V$. Take $V-z$ busy
dots if possible. Otherwise take all busy dots and enough free dots
to make up the difference. The first choice keeps the free dots
and can only decrease the hidden count. The second choice uncovers
everything. In either case every remaining hidden dot still has an
available neighbor. That neighbor could not have been played while
leaving this dot hidden. Induction gives value $z$. Since $g\ge H$
and $g\le V$, only $V$ remains possible.

In particular, a board where every vacancy is available has value
equal to its remaining size.

## 3. A threshold at four edges

A tree of diameter at most three with at least two vertices consists
of two adjacent centers with $a$ and $b$ extra leaves respectively.
Take the middle edge of a longest path of length three, or any
central edge for a star. A vertex any farther from this edge extends
the longest path. Call the result a double star.

After playing the first center there are $a$ available leaves and the
other center, whose $b$ leaves are hidden. If $a<b$, touching that
center always leaves at least $b$ free dots, so the score is $a$.
For $a\ge b$ the upper-bound test gives $a+b+1$. This also works
if $b=0$. An opening on an extra leaf forces its center next and
so scores 1 exactly when $a=1$ and $b>0$, and 0 otherwise. Swap $a,b$
for the other two types of opening. Taking mex gives

| Extra leaves | Blank value |
| --- | ---: |
| $a=b=0$ or $a=b=1$ | 0 |
| $\min(a,b)=1$ and $\max(a,b)\ge 2$ | 2 |
| All other cases | 1 |

A single dot has value 1.

At diameter at most four choose a **hub** within two edges of every
dot. For diameter four take the midpoint of a longest path. A path
from it of length at least three could be joined to a two-edge half
of the longest path in another direction, a contradiction. Smaller
diameters were covered above.

Write $l$ for the number of leaves attached directly to the hub.
Every other neighbor is a **branch head**, with $m\ge 1$ leaves of
its own, called tips. Record these sizes, with repetitions, in $M$.
The tree has $1+l+\sum_{m\in M}(1+m)$ vertices.

Assume $l\ge2$. The scores are especially simple.

| Opening | Value after the opening | Reason |
| --- | --- | --- |
| Hub | At least $l$ | Its direct leaves are free. |
| Direct leaf | 0 | The forced hub reply leaves at least one free dot. |
| Branch head with $m<l$ tips | $m$ | The tips are free. Any move on the hub releases $l$ more. |
| Tip | 1 if it is an only tip, else 0 | The forced head reply leaves $m-1$ free tips. When $m=1$ only the hub is then available, and taking it gives positive value. |

Every head, even one with $m\ge l$, scores at least $m$. Consequently
if $1\le k<l$ and all the sizes $1,\ldots,k-1$ occur but $k$ does
not, the value of the tree is $k$. For $k=1$, a tip cannot score 1
without a size-one branch. For each $k\ge1$ take $l=k+1$ and exactly
one of each size from 1 through $k-1$. This uses

$$
1+(k+1)+\sum_{m=1}^{k-1}(1+m)=\frac{(k+1)(k+2)}2
$$

vertices. At $k=0$ a single edge works. The [size proof](SIZE.md)
shows how close this construction comes to the smallest possible size
at diameter four.

## 4. The only winning dot

Fix $k\ge3$ and $l>k$. Put the tree just described on the right,
using $l$ direct leaves. To get the left board, detach one of the two
tips of the size-two branch and join it directly to the hub. Keep all
other edges in place. The left board now has $l+1$ direct leaves, two
one-tip branches and no two-tip branch. Here are all the scores.

| Where | Left | Right |
| --- | --- | --- |
| Direct leaf | 0 | 0 |
| Hub | At least $l+1$ | At least $l$ |
| One-tip branch, either dot | 1 | 1 |
| Head with two tips | Absent | 2 |
| Head with $j$ tips for $3\le j<k$ | $j$ | $j$ |
| Any other tip | 0 | 0 |

The unopened values are 2 on the left and $k$ on the right.
No move on the left reaches $k$. Exactly one move on the right
reaches 2. **Play the head of the two-tip branch on the right.**

For $k=3,l=4$ the hub scores are both 9 by the upper-bound test.
The two opening lists, retaining only distinct numbers, are $\{0,1,9\}$
and $\{0,1,2,9\}$. For $k=998,l=1499$ the same proof works with

$$
2(1+l)+(k-1)(k+2)=1{,}000{,}000
$$

legal opening dots. No large game tree is needed.

## 5. Scope of verification

[Game](lean/Game.lean) gives the ordinary post-opening move relation
and a separate mex for the opening. [Front](lean/Front.lean),
[Strict](lean/Strict.lean) and [Saturation](lean/Saturation.lean)
prove the general tests. [Pair](lean/Pair.lean) proves the
two-board outcome for independent moves including unopened boards.

[Short](lean/Short.lean) covers every double star. [Trees](lean/Trees.lean)
supplies an explicit finite type with hub, direct leaves, heads and
tips, along with simplicity, radius at most two and acyclicity.
[Witness](lean/Witness.lean) gives every requested value.
[Hinge](lean/Hinge.lean) checks the bijection changing a single
attachment. [Puzzle](lean/Puzzle.lean) proves uniqueness, including
the counts of 20 and one million. The elementary passage from a
diameter condition to a double star or a two-layer description is
given on paper above. See the [audit](lean/Audit.lean) for the
formal statements checked.
