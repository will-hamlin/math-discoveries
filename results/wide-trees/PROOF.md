# How many neighbors does a million take?

A tree will play the part of a pile of coins. You can draw as many dots as
you like. How many lines must you allow at a single dot?

## The game

Start with an unmarked finite nonempty tree and $k$ coins. On a turn do
**one** of the following.

* Remove any positive number of coins.
* Play on the tree. For the first tree move, mark one dot. After that,
  mark any nonempty selection of blank dots that touch an already marked
  dot. Check eligibility at the start of the turn.

The last player to move wins. Say that the tree **matches** $k$ coins if
the player about to move loses with perfect play. This is the ordinary
disjunctive sum of a Nim pile and [Oginuma and Shinoda's
LinkStones](https://arxiv.org/pdf/2612.31793v1#page=12).

**Answer.** For a million coins the minimum possible maximum degree is
**20**. More generally, for every integer $d\ge3$, the blank-tree values
at maximum degree **at most** $d$ are exactly

$$0,1,2,\ldots,2^d.$$

So the minimum for $k\ge2$ is $\max(3,\lceil\log_2 k\rceil)$.
One dot matches one coin and a single edge matches no coins. At degree
zero only the single dot is possible. At degrees one and two only 0 and
1 occur. We allow arbitrarily large trees. No minimization of area, order
or diameter is implied.

**A second conclusion.** For $d\ge3$, given any finite list of numbers from 0 to
$2^d-1$, one can specify distinct dots of **one** tree of maximum degree
at most $d$ whose first moves leave exactly those numbers, in order.
Each specified dot can be placed in its own branch, with the same
guarantee however the branches are connected beyond their attachment
points, provided the result is a tree and the degree limit is respected.
This applies to repeated requests too.

## 1. What a number means

Label any finished position 0. Label every other position by the smallest
nonnegative integer missing from the labels of its legal replies
(the **mex**). Write $g$ for this number. A move may raise the label. Every smaller
number is available and the current number is absent. The procedure terminates since every move
uses up at least one dot or coin.

A pile of $k$ coins has label $k$. Equal labels on the tree and pile
lose, since a move breaks equality and the opponent can always restore
it by moving on the side with the larger label. The last position has
two zeros. Thus matching is precisely equality of labels.

Write $s(v)$ for the tree label **after** starting at dot $v$. A dot of
degree $r$ has $2^r-1$ possible nonempty replies. Therefore
$s(v)\le 2^r-1$. Before play, the tree label is the mex of all $s(v)$,
so it is at most $2^d$. In particular, 19 neighbors can only get us to
524,288. To get the opposite inequality we need many scores on one tree.

## 2. Paths make pairs

After the first mark, each unexplored branch can be viewed as a rooted
tree. A turn selects any nonempty subset of its visible roots, replacing
each selected root by its children. Those children become playable on the
next turn. Cutting the edges to the marked part gives exactly this rule,
since the graph is a tree and the marked part stays connected.

Write $X*Y$ for two such forests side by side. A move can be in either
forest **or both**. Regrouping forests changes no choices. The empty
forest has value zero. We use

$$g(X*Y)=0\quad\Longleftrightarrow\quad g(X)=g(Y)=0.$$

Indeed, if at least one side is nonzero, move in every nonzero side to
zero. If both are zero, every move changes at least one to a nonzero
value. Induction on the unmarked dots proves the equivalence.

Let $P_n(T)$ mean a path of $n$ forced steps, then the arbitrary forest
$T$. A step can be combined with a move in another branch. Write $P_n$
when $T$ is empty. Its value is $n\bmod 2$. Write $|X|$ for the number
of dots in $X$.

**Pair lemma.** For $n>|X|$,

$$\{g(X*P_n(T)),g(X*P_{n+1}(T))\}=\{2g(X),2g(X)+1\}.$$

To prove this, show first that the value at length $n$ divided by two
and rounded down is $g(X)$. Use induction on $|X|$. For each move
$X\to Y$, one can leave the path alone or also take its first step.
As $n-1>|Y|$, these options cover the pair belonging to $g(Y)$ by
induction. They cover every number below $2g(X)$ and neither member of
the desired pair. The one remaining move, a path step alone, can remove
at most one member from consideration. This proves the quotient claim,
including when $X$ is empty. The two successive lengths have different
values since one can move to the other. This proves the pair lemma.

In particular, if $g(X)=0$, a long **plain** arm gives
$g(X*P_n)=n\bmod 2$ by the zero rule. Also, any number below $2^r$
can be made using at most $r$ ordinary paths. Start with the empty
forest and append one path per binary digit, most significant first.
At each step use one of the two lengths $|X|+1,|X|+2$ to append the
required bit. This makes an isolated opening. Joining openings takes
more work.

## 3. Two forks fix the troublesome bits

Fix a budget $H$ on the number of dots in a local forest $X$. We want a
branch with predictable behavior **simultaneously** for all $|X|\le H$.
Set

$$U_H=P_{2H+2}*P_{4H+3},\qquad A_H=P_1(U_H).$$

The second arm is longer than the first and $X$ combined. Put two such
forks side by side, enlarging the second budget to cover the first fork
too. Finally add a shared handle of one or two steps.

$$V_H=A_H*A_{H+|A_H|},\qquad R_H=P_1(V_H),\qquad S_H=P_2(V_H).$$

Both $R_H$ and $S_H$ present a single playable root. No internal dot
has more than two children. The following entries are the values of the
indicated forest played alongside $X$.

| Added forest | $g(X)=0$ | $g(X)=1$ | $g(X)=2$ | $g(X)\ge3$ |
|---|---:|---:|---:|---:|
| $U_H$ | 1 | $\ge4$ | $\ge4$ | $\ge4$ |
| $A_H$ | 0 | 2 | 3 | $\ge4$ |
| $V_H$ | 0 | 3 | $\ge4$ | $\ge4$ |
| $R_H$ | 1 | 2 | $\ge4$ | $\ge4$ |
| $S_H$ | 0 | 3 | $\ge4$ | $\ge4$ |

The first row follows by pairing twice, using even then odd parity in
the zero column. To check any one-step handle, put $f(X)=g(X*F)$ and
$w(X)=g(X*P_1(F))$. The exact options are

$$f(X),\qquad f(Y),\qquad w(Y)\quad(X\to Y).$$

Use induction on $|X|$ within each new row. A child of value $j$ exists
if $j<g(X)$ and is impossible if $j=g(X)$. Children of *higher* value
are allowed.

* For $A_H$, zero inputs miss 0. Positive inputs have a zero child
  offering 0 and 1. At input 1 nothing offers 2. For inputs at least
  2 a child of value 1 adds 2. At input 2 nothing offers 3, since only
  a child of value 2 could do so. For larger inputs such a child adds 3.
* For $V_H$, apply the $A$ row twice. The budget of the second fork is
  large enough even for the whole first fork.
* For $R_H$, input 0 offers 0 and misses 1. Positive inputs get 0 and
  1 from a zero child. Input 1 has its own preceding entry 3, and no
  option giving 2. Larger inputs have a child of value 1 adding 2 and 3.
* For $S_H$, input 0 misses 0. Positive inputs get 0 and 1 from a
  zero child. Input 1 has its own preceding entry 2, and no option giving
  3. Larger inputs have a child of value 1 adding 2 and 3.

Thus $R_H$ excludes 0 and 3, while $S_H$ excludes 1 and 2.

## 4. Four gates protect a whole opening

Fix $d\ge3$. Set $r=d-3$ and $Q=2^{d-2}=2^{r+1}$. Split the possible
opening scores into four consecutive intervals of $Q$ numbers each.
Interval $i$ is $[iQ,(i+1)Q)$ for $i=0,1,2,3$.

A **gate** is a dot reached along a path. It has one incoming edge and
$d-1$ outgoing edges. Immediately *after* marking it, the newly available
branches are the following, listed in the order used for calculation.

1. Use one branch from Section 3, $R_H$ for $i=0,3$ or $S_H$ for
   $i=1,2$. Here $H$ bounds all dots that might still be in play on
   the incoming side. Increase the budget by the size of that branch.
2. For each of $r$ additional branches, with current budget $B$, add a
   plain odd arm of length $2B+1$ and increase $B$ by that length.
3. The final branch has $2B+2$ path dots followed by an arbitrary
   continuation. This can include the next gate. Use $3B+3$ as the next gate's budget.
   This covers $B$ old dots, the present gate and the $2B+2$ path dots,
   even if we later choose to start at the next gate.

Suppose $X$ is the remaining incoming forest after the turn that marked
the gate. Since eligibility is checked before the turn, **none** of the
new branches have been played yet. The first branch makes a number
different from $i$. Each further arm and the final path doubles and adds
a bit by the pair lemma. Thus the value at this moment, divided by $Q$
and rounded down, is different from $i$. **No score in interval $i$
can occur on crossing this gate**, regardless of the continuation.

Put gates in descending order $3,2,1,0$ from the opening toward the
outside. To protect just the first $l$ intervals, start at $l-1$.

**Why changes cannot travel back.** Two values agree below $C$ when
they are either equal or both at least $C$. If corresponding options
agree below $C$, the two mex values agree below $C$, since precisely
the same labels below $C$ are offered. Work backward from gate 0.

* Immediately after crossing gate 0 the two values are both at least
  $Q$. Therefore they agree below $Q$ at all earlier positions. This
  is induction on the finite number of dots remaining before the cut,
  including all side branches. Until the gate is crossed the two
  continuations give identical move choices.
* Suppose agreement below $iQ$ already holds at positions before gate
  $i-1$. These include the positions just after crossing gate $i$.
  Since neither score there lies in interval $i$, agreement there
  extends to $(i+1)Q$. Propagate that agreement back as before.

Equivalently, the induction runs over all incoming forests up to the
stated budget. Adding a fixed side branch of size $s$ uses $s$ units of
budget, and prepending a path uses none. Its steps may use up other dots
but cannot add to the incoming forest. The extra budget for paths is used only
when starting on the gates themselves. With four gates, the entire range
below $2^d$ is protected.

## 5. Building the tree

For a requested opening score $j<lQ$, where $1\le l\le4$, construct at
most $d-1$ plain arms $X$ of value $\lfloor j/2\rfloor$ using Section 2.
At their common center add one more branch. It begins with either
$|X|+1$ or $|X|+2$ dots, then the same $l$ gates with initial budget
$2|X|+3$. First test the two choices with an empty continuation. The
pair lemma guarantees exactly one that gives $j$. Keep that length.
Since $j<lQ$, the indicated opening has value exactly $j$ for **any**
continuation. This choice is finite and may be computationally expensive.

Take one such piece per requested opening. Attach each piece's last path
to its own vertex of a common new path, with the new vertex belonging
to the arbitrary continuation. The entire network is a tree, as each
piece meets the new path by a single edge. A new path vertex has degree
at most three. Centers and gates have degree at most $d$, internal
fork dots at most three, and other dots at most two. This proves the
simultaneous prescription result. Taking $l=4$ and requesting **every**
$j$ from 0 through $2^d-1$ proves that the blank tree can reach $2^d$.
No other opening can reach that value by the degree bound.

## 6. Hitting an exact intermediate value

Extra openings matter here. To get blank value $k$ we must offer
$0,\ldots,k-1$ and **miss** $k$. For $d\ge4$ it suffices to treat
$2^{d-1}\le k<2^d$. Smaller values follow at lower degree.

Take $l=\lfloor k/Q\rfloor+1$, either 3 or 4. Use the construction with
$l$ gates for each $j<k$. The centers offer exactly the requested
numbers. All dots other than centers and gates have degree at most
three, so have opening score at most $7<k$.

* Starting at the **first gate**, the inward branch consists of the
  short path, the center and its arms. It has at most
  $(|X|+2)+1+|X|=2|X|+3$ dots. The first gate therefore excludes the
  interval containing $k$ even for a start at that gate.
* Starting at a **later gate**, look back toward the preceding gate.
  The inward branch has $2B+2$ path dots and then the preceding gate
  itself, an odd number of forced steps. After these steps at least
  one of its plain odd arms is available, since $r=d-3\ge1$.
  The zero rule makes that remaining forest nonzero. An odd number of
  forced steps before a nonzero game gives value **zero**. The budget
  update in Section 4 ensures that the whole inward branch fits.
  The first helper therefore gives 0 or 1 by the table, so the whole
  opening is below $2Q=2^{d-1}\le k$.

This exhausts the dots. The blank value is $k$.

## 7. The small cases

At degree three the [earlier small trees](../thin-trees/PROOF.md) give
every value from 0 through 8. They can also be checked directly by the
finite examples in [the verifier](verify.py).

A connected tree of maximum degree at most two is a path. The path
result is [Oginuma and Shinoda, Theorem 3](https://arxiv.org/pdf/2612.31793v1#page=3),
credited there to Oginuma's thesis. Here is a short derivation.
With an even number
of dots every start leaves two arms whose lengths sum to an odd number,
so no start gives zero. With an odd number of dots an endpoint gives
zero and no start gives one. Indeed, the remaining arms are both even
or both odd. In the latter case the two-arm value is at least two by
the [ordinary path pair lemma](../thin-trees/lean/Twice.lean), using
the longer arm as the added one. That lemma permits equality of lengths
when the continuation is empty. For completeness, the proof in Section 2
works with $n\ge |X|$ for a plain arm, starting with the empty $X$ and
the alternating single-arm values. Thus the path values are 0 and 1.

Combining the upper bound and constructions proves the claimed spectrum
and minimum degree. Since $2^{19}<1{,}000{,}000<2^{20}$, twenty neighbors
are necessary and sufficient.

## 8. One coin count, one winning dot

Here is a stronger consequence of the extra-opening check. For $d\ge4$
prescribe any finite multiplicities for the labels in $[3Q,4Q)$, even
zero. Use four gates on every piece. The first gate excludes this entire
interval, all later gates give less than $2Q$, and all remaining
noncenters give at most 7. Thus these multiplicities hold **exactly**.
We may also request lower labels as often as desired, with no upper
bound on their incidental appearances. In the empty-list case we can
always add a lower-label request.

In particular, request each score from 0 to $2^d-1$ once. The blank
value is $2^d$. For **each** pile from $3Q$ through $4Q-1$ there is
exactly one winning first move. Taking coins could only lower a pile
already smaller than the blank label. On the tree, exactly one center
restores equality. Each pile points to a different dot. For degree 20
that is 262,144 separate answers from 786,432 to 1,048,575 inclusive,
including 1,000,000. The tree for this challenge has value 1,048,576.
The tree that *matches* a million in Section 6 is a different tree.

For $d=3$ the [small example](../thin-trees/lean/Maximum.lean) has
exactly one opening for 6 and one for 7. Letter the vertices A to P
in their zero-based index order. F wins with six coins and M with seven.
The [literal checker](verify.py) generates the labels from the edges.

## 9. How big is the construction?

The degree guarantee comes at a cost. A polynomial bound is possible
even when the degree is minimal. The following size refinement is a
paper argument, with shorter lengths than those used for the Lean checks.

Keep the helper forks as written. In Section 4 take each plain odd arm
to be the smallest odd length greater than the current budget $B$, and
the final path the smallest even length greater than $B$. Increase the
next gate's budget to $B$ plus the actual final path length plus one.
The pairing argument uses only strict length dominance. The reverse
argument uses only that same dominance and the specified parities.

Each appended binary digit takes a forest of size $s$ to one of size at
most $2s+2$. Thus $|X|\le 2^d-2$ and the initial budget is less than
$2^{d+1}$. The two forks together have $48H+48$ dots since
$|A_H|=6H+6$. With the handle, the first budget update gives at most
$49H+50$. Every remaining update gives at most $2B+3$, including the
last update counting the gate itself. Consequently the quantity
$H+3$ grows by a factor of at most $49\cdot 2^{d-2}$ per gate. Four
gates give $O(2^{5d})$ dots per requested opening, including its center
and all side arms. There are at most $2^d$ requests for an exact blank
value, plus one path vertex per request.

For $k>8$ choose $d=\lceil\log_2 k\rceil$. Since $2^d<2k$, this gives
a tree of value $k$ with the minimum possible maximum degree and
$O(k^6)$ vertices. The estimate concerns size. Finding the arm
lengths by mex evaluation may take much longer.
