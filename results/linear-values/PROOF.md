# Draw one line

The rule comes from [Oginuma and Shinoda, §6](https://arxiv.org/pdf/2612.31793v1#page=12).
Our question is how many vertices it takes to balance an ordinary pile of
$k$ coins. The puzzle and size estimates are our own formulations.
See [prior work and search limits](../tree-values/STATUS.md).

## 1. A board in your notebook

Draw AB, AC, AD, CE and DF. You get to add **one** of the ten missing
lines. Your opponent then moves first. Take any positive number of coins,
or mark dots, each turn. The first dot move marks one dot anywhere.
Every later dot move marks any nonempty set of blank dots, each adjacent
to a dot marked **before** this turn. Either player's marks count. The
last move wins.

A position's **value** is the least whole number missing from the values
left by its legal moves. With no moves the list is empty and the value
is 0. This rule is called mex. For a blank board the list is the set of
scores left by opening on each dot. A pile of $k$ coins has value $k$.

**Play second when the two values agree.** Any move changes one value.
On your turn, reduce the larger value to the smaller one. The definition
ensures this is possible, even if the larger value is on an untouched
board. Restoring equality wins since the game ends at 0 against 0.
Unequal starting numbers therefore favor the first player.

| Added line | A | B | C | D | E | F | Coins balanced |
|---|---:|---:|---:|---:|---:|---:|---:|
| AE or AF | 5 | 0 | 1 | 1 | 1 | 1 | 2 |
| BC | 1 | 1 | 5 | 1 | 0 | 1 | 2 |
| BD | 1 | 1 | 1 | 5 | 1 | 0 | 2 |
| BE | 0 | 0 | 0 | 2 | 0 | 0 | 1 |
| BF | 0 | 0 | 2 | 0 | 0 | 0 | 1 |
| CD, CF or DE | 1 | 1 | 1 | 1 | 1 | 1 | 0 |
| **EF** | **5** | **0** | **1** | **1** | **2** | **2** | **3** |

Here is the entire hand calculation for EF. Once all blank dots are
available the score equals the number remaining, since any positive
number can be used. In all other reachable nonblank positions the
following eleven rows suffice, up to reflecting C with D and E with F.
Work down the table. Ignore duplicates in the middle column.

| Marks | Scores reachable next | First missing |
|---|---|---:|
| CDEF | 1 | 0 |
| ABC | 1, 2 | 0 |
| CEF | 0, 1, 2 | 3 |
| AB | 0, 2 | 1 |
| AC | 0, 1, 2, 3 | 4 |
| CE | 2, 3 | 0 |
| EF | 0, 3 | 1 |
| A | 0, 1, 2, 3, 4 | 5 |
| B | 1 | 0 |
| C | 0, 3, 4 | 1 |
| E | 0, 1, 3 | 2 |

For example, after E you can add C, F, or both. Those rows are CE, EF
and CEF, worth 0, 1 and 3. The first missing number is 2. The opening
scores give 0, 1, 2 and 5, so the blank board balances three coins.

* If they mark A, mark C and D in one move. B, E and F are now all
  available. Whatever they take from one side, take the same number
  from the other.
* Against B take all three coins. Against C or D take two. Against E
  or F take one.
* If they take coins, mark B for 0 left, C or D for 1, E or F for 2.

The [finite check](lean/Tables.lean) establishes every row of the
first table from the actual rule on the six dots. [The final proof](lean/Pencil.lean)
handles the ten lines, any coin count and the replies above.

A [separate enumeration](verify.py) gives minimum orders 2, 1, 5, 6
for values 0, 1, 2, 3 among connected nonempty simple graphs. Restrict
to trees and the orders are 2, 1, 5, 7. Among the four six-vertex
shapes of value three, EF is the only one with exactly one cycle.
A tree that works has a center with one direct leaf and two other
neighbors bearing one and two leaves respectively.

## 2. What happens for large piles?

**Theorem.** For every $k\ge1$ some connected simple graph of value
$k$ has at most $310k$ vertices and a vertex adjacent to every other
vertex. At least $k$ vertices are necessary on any graph, since
$k$ different opening scores are required. Thus the minimum possible
order grows linearly. The [tree bound](TREES.md) rules out every
linear bound for trees, even with unrestricted diameter.

We will assemble disjoint blocks that offer every opening score below
$k$ and never offer $k$. A blank-board move chooses a single component,
and no other component can be reached later. Connect them at the end.

**Three facts used below.** After the opening, vacant vertices are
available or hidden. An available vertex is free if it has no hidden
neighbor. Write $F,H,V$ for the numbers of free, hidden and vacant
vertices. The [elementary arguments](../tree-values/PROOF.md#2-two-useful-tests)
and Lean proofs apply also to the isolated blocks.

1. The score lies between $F$ and $V$. A move confined to free dots
   strictly lowers the score, since every reply could have been
   included in that move.
2. For a specified set of $i$ free vertices, if every move going
   outside it gives a score above $i$, the current score is $i$.
3. If every hidden vertex has an available neighbor and $F\ge H$,
   the score is $V$. The hidden vertices may be adjacent to each other.

We also use a truncation observation. Suppose a region of positions
has extra moves leaving the region, all with resulting scores above
$k$. For each $i\le k$, having score $i$ is unchanged by deleting all
those moves. Induct from the end of the game. To have score $i$, the
move list must contain every smaller number and omit $i$. All these
tests are preserved.

**Connection.** Add one hub adjacent to every vertex, together with
$k+1$ new leaves adjacent only to it. Starting inside the old graph,
any move that first uses the hub leaves all the new leaves untouched
and every remaining vertex available. Its score is above $k$.
Truncation therefore preserves the opening scores through $k$.
The hub itself opens above $k$. A leaf opens at zero, since the only
reply takes the hub and leaves a positive score. This gives the required
connected graph for $k>0$. For zero an edge suffices.

## 3. One block for many opening scores

Fix $n\le k$. The block will supply $m,m+1,\ldots,n-1$ where $m=n-t$.
Take a clique $A$ of $t$ selectors, an independent set $B$ of $b$ dots,
and a clique $D$ of $d$ reserve dots. There are no edges from $B$ to $D$.
Selector $j$ for $0\le j<t$ misses exactly the sets $H_j$ in $B$ and
$R_j$ in $D$. All other selector edges are present.

Use parameters satisfying the following conditions, where $N=t+b+d$.

* $m\ge2$, $b\le2m$, $d>b$, $N\ne k+1$, and either $b>k$ or $b+t\le k$.
* Every vertex of $B$ and $D$ has a neighbor in $A$. Every selector sees
  some vertex of $D$.
* $|H_j|=b-(m+j)\le |R_j|$ and $|H_j|+|R_j|>m+j$.
* For distinct $i,j$,
  $2|H_i\cap H_j|+|R_i\cap R_j|\le |H_j|$.

**Open at selector $j$.** All $m+j$ visible dots in $B$ are free. Every
selector is occupied or available. This remains true and gives each
hidden dot an available neighbor. None of $H_j\cup R_j$ can be marked
on the next turn. If that turn touches $D$, all of $R_j$ become free,
and at most $|H_j|$ vertices stay hidden. If it touches another
selector $i$, at least $|H_j|-|H_i\cap H_j|$ new dots are free in $B$.
At most $|H_i\cap H_j|+|R_i\cap R_j|$ stay hidden. In either case
fact 3 makes the score the vacant count, greater than $m+j$. Fact 2
now proves that the opening score is exactly $m+j$.

**Open in $B$.** Every reply uses a selector, exposing at least one
other dot of $B$ that is free since $m\ge2$. All replies have positive
score, so this opening has score zero.

**Open in $D$.** Until the first selector is used, only reserve vertices
can be marked. The move using the first selector leaves all $b$ dots
of $B$ vacant, at least $m$ of them free. Both cliques are fully visible.
Thus $F\ge m\ge b-m\ge H$, so the score equals the vacant count and
is at least $b$.

* If $b>k$, truncation reduces the test to the clique $D$ alone. Its
  opening score is $d-1\ge b>k$.
* If $b+t\le k$ and $N\le k$, fewer than $k$ dots remain.
* Otherwise $b+t\le k$ and $N\ge k+2$. From the opening, take one
  visible selector and $N-k-2$ other reserve dots, possible since
  $0\le N-k-2\le d-1$. Exactly $k$ vacancies remain. By the preceding
  paragraph the reply scores $k$, so the opening cannot score $k$.

## 4. Choosing the omitted neighbors

For $n>224$ choose the unique power of two $t$ with $28t<n\le56t$.
Thus $t\ge8$. Write $p=\lfloor(n-1)/t\rfloor$, $h=\lfloor(p-1)/3\rfloor$.
Set $c=h$ if $k<m+ht$ and $c=h-1$ otherwise. Put

$$r=p+2-c,\qquad b=m+ct,\qquad d=8rt+[t+b+8rt=k+1].$$

The extra vertex prevents the one troublesome block order. The choice
of $c$ gives $b>k$ or $b+t\le k$. For $28\le p\le55$, both possible
choices give $3c+1\le p$, $c\le r$, $r+8\le4c$ and $8r\ge p+c+1$.
These short inequalities can be checked directly on the 28 integers.
In particular $4ct\le b\le2m$ and $d>b$.

We need $t$ words of length $t$ over $q$ letters for each of $q=4,8$.
Distinct words must agree in at most $t/q$ positions. Words 0 and 1
must disagree everywhere. If $t\le q$, use constant words. Otherwise
write $t=qu$, $j=au+j'$ and $x=zu+x'$ with $0\le j',x'<u$. Set

$$w_t(j,x)=M_q(a,z)\mathbin{\mathrm{xor}}w_u(j',x').$$

Only one property of the [two small tables](lean/Letters.lean) is
needed. For $a\ne b$, the values $M_q(a,z)$ XOR $M_q(b,z)$ are all
distinct as $z$ varies. For equal initial letters $a$, induction gives
the agreement bound. For different ones, at most one $z$ works at each
$x'$. Since $u\ge2$, words 0 and 1 retain the disjointness property.

Use $c$ copies of the four-letter construction. Number the $B$ dots
from zero. For $0\le x<ct-j$ put the following vertex in $H_j$.

$$x+ct\,w_t(j,x\bmod t).$$

For $R_j$ do the same with eight letters, $r$ copies and all $rt$
positions. Disjointness of masks 0 and 1 guarantees visibility from
some selector. The overlaps are at most $ct/4$ and $rt/8$. Twice the
first plus the second is at most $(c-1)t<|H_j|$. Also
$|H_j|+|R_j|=(p+2)t-j>m+j$, as required.

## 5. Paying for the blocks

Start with $n=k$. After each block set $n$ to the old $m$. Once
$n\le224$, supply the remaining scores with cliques of orders
$1,\ldots,n$. Their cost is $n(n+1)/2$. Their opening scores are
$0,\ldots,n-1$.

For a large block its order is at most $(9p+18-7c)t$, since
$m\le pt$ and the padding is at most $t$. As $3c\ge p-6$,
three times the order is at most $(20p+96)t$. Within a fixed width
$p$ decreases by one until it reaches 28. Put $C(p)=10(p-27)(55-p)$.
Then

$$C(p)+20p+96=926+C(p-1).$$

The credit is nonnegative and vanishes at 27 and 55. Summing over each
stretch ending at 28 therefore charges at most $926t$ per block for
three times its order, even if the stretch starts below 55. The base
cliques fit the same per-score budget. Thus for $k>224$ we use at most
$926k/3+k+2\le310k$ vertices with the hub and leaves. For $1\le k\le224$
the clique sum plus $k+2$ gives the bound directly.

The construction can be addressed without generating an edge list.
[build.py](build.py) stores the block boundaries and computes individual
adjacencies, with one pass through the digits of a selector. The proof
of existence, including the cost, is [formalized](lean/LinearSize.lean).
The particular Python implementation is tested separately.
