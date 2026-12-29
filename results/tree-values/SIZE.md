# Why seven is special

**Theorem.** Suppose a tree of diameter at most four has $N$ vertices
and blank LinkStones value $k\ge4$. Then

$$
N\ \ge\ \binom{k}{2}+2.
$$

Equality holds for exactly one tree up to isomorphism. It has value
seven, with two direct leaves at the hub and one branch of each
size 1 through 5. It has $1+2+2+3+4+5+6=23$ dots.

We use the hub description and the two free-dot tests in
[the main proof](PROOF.md). The statement for small diameter reduces
to that description by the longest-path argument there.

## 1. After the hub

With the hub occupied, write $f$ for the number of free leaves and
$M$ for the multiset of sizes of branches whose heads are unplayed.
Every unplayed head has all its tips hidden. Write $F(M,f)$ for the
value. The moves pick a submultiset $B$ of heads and leave $r$ old
free dots unplayed. They go to

$$
F\left(M\setminus B,\ r+\sum_{m\in B}m\right),
\qquad 0\le r\le f,\quad B\ne\varnothing\ \text{or}\ r<f.
$$

Each such choice is legal. The new tips appear only on the next turn.
For fixed $M$ the function is strictly increasing in $f$ by the
free-dot argument. In particular $F(M,f)\ge f$.

Let $a,b$ count occurrences of 1 and 2 in $M$. The complete tests
for the first three values are

| Value | Necessary and sufficient condition |
| ---: | --- |
| 0 | $f=0$ |
| 1 | $f=1$ and $a$ even |
| 2 | $f=2$, $a=0$, $b$ even, **or** $f=1$, $a$ odd and either $a>1$ or $b$ odd |

To check the table, induct on the number of vacancies. For a
destination worth at most two the sum of opened sizes is at most
two. If $u,v$ are the numbers of size-one and size-two branches
opened, the only pairs to try are $(0,0),(1,0),(2,0),(0,1)$.
Substitute $(r+u+2v,a-u,b-v)$ into the same row. No move from a
listed case stays in that row. For example, a case worth 2 with
$f=2,a=0,b$ even cannot open a size-one branch and opening a
size-two branch makes $b$ odd. From $f=1$ in that row, opening
one size-one branch leaves $a$ even. To get 2 with $a'=0$ would
require $a=1$ and $b$ even, precisely the excluded case. Opening
two ones leaves odd $a'$, and opening a two leaves odd $a'$ as well.

For completeness, consider any row $z$ for which none of the tests
up to $z$ holds. There must be an option to that row.
For 0, take just all free dots. For 1, keep one free dot if $a$ is
even, otherwise open one size-one branch and take all free dots.
For 2 use the following choices, where $r$ counts **old** free dots
left behind.

| Counts | $(u,v,r)$ |
| --- | --- |
| $a=0$, $b$ even | $(0,0,2)$ |
| $a=0$, $b$ odd | $(0,1,0)$ |
| $a$ odd, $a=1$ and $b$ even | $(1,0,1)$ |
| Other odd $a$ | $(0,0,1)$ |
| $a=2$, $b$ even | $(2,0,0)$ |
| Other positive even $a$ | $(1,0,0)$ |

The excluded tests ensure there are enough old free dots and that
every move is nonempty. This proves all three rows by mex.

## 2. Before the hub

Write $l$ for the number of direct leaves. Open a branch head of
size $m$ and let $R$ be $M$ with that occurrence removed. With $r$
of its own tips still unplayed and the hub untouched, the value is

$$
Q(r)=\operatorname{mex}
 \left(\{Q(j):0\le j<r\}\cup\{F(R,l+j):0\le j\le r\}\right).
$$

One can play tips only, or the hub and any subset of tips. The head's
opening score is $Q(m)$. We have $Q(m)\ge m$. By the exact lower-bound
test and strict increase of $F$ in its second variable,

$$
Q(m)=m \quad\Longleftrightarrow\quad F(R,l)>m.
$$

A leaf opening has just one reply, so always scores at most one.

If $l=0$, the hub scores zero. All heads score strictly more than
their sizes, since $F(R,0)=0$. A tip scores zero since after the
forced head reply one can take the hub and all remaining tips to
reach zero. No opening scores one. Thus $l\ge1$ is necessary.

If $l=1$, the previous table yields the following restrictions.

* For even $a$, the hub scores 1. A size-one head scores 1 because
  removing it leaves odd $a'$, so $F(R,1)>1$. All larger heads have
  $F(R,1)=1$ and therefore score above their sizes. No 2 occurs.
* For $a=1$ and even $b$, the hub scores above 2. On the size-one head
  the two values $F(R,1),F(R,2)$ are 1 and 2, so $Q(0)=0$ and
  $Q(1)=3$. Any size-two head has $F(R,1)=2$ and scores above 2.
  Again no 2 occurs.
* For $a=1$ and odd $b$ the hub scores 2. The size-one head has
  $F(R,1)=1$ and $F(R,2)>2$, hence $Q(1)=2$. Size-two heads have
  $F(R,1)>2$ and score 2. Size-three heads have $F(R,1)=2$ and score
  above 3. No 3 occurs.
* In the remaining case $a\ge3$ is odd. The hub scores 2. Each
  size-one head has $F(R,1)=1$ and $F(R,2)>2$, so also scores 2.

For $k\ge4$, the only possibility with $l=1$ is the last case.
For $l\ge2$, a score of 1 requires at least one size-one branch by
the opening rules, and its head scores 1.

## 3. Counting the necessary branches

Every number $2,\ldots,k-1$ must occur as an opening score.
At most one can be supplied by the hub. The size-one heads supply
none beyond that one in the $l=1$ case, and otherwise give 1.
A leaf cannot help. Different remaining scores require different
sizes of at least two, since equal branches can be exchanged by
symmetry. Thus we need at least $k-3$ distinct sizes of at least two.

The hub, direct leaves and size-one branches cost at least
$1+l+2a\ge5$ vertices, with equality only for $l=2,a=1$.
Buying the smallest possible remaining sizes gives

$$
N\ge 5+\sum_{j=2}^{k-2}(j+1)=\binom{k}{2}+2.
$$

Equality forces precisely two direct leaves and one copy of each
size from 1 through $d=k-2$. No further branches fit.

## 4. A finite calculation for arbitrarily many branches

For those candidate shapes, let $S_d=\{1,\ldots,d\}$. The following
calculation uses the recurrence from Section 1. **Cap every answer
at 7.** A move opening a branch larger than six creates at least seven
free dots. A state with at least seven free dots already scores at
least seven. Neither can affect the existence of a move to 0 through 6.
Induction therefore lets us delete every branch larger than six when
computing capped scores. At most $2^6\cdot7=448$ entries remain.

Here is the whole calculation in pseudocode. The final operation
takes the first missing nonnegative number and then caps it at seven.

```text
T(S, f):
    if f >= 7: return 7
    seen = {}
    for B in all subsets of S:
        for r = 0, ..., f:
            if B is empty and r == f: continue
            insert T(S minus B, r + sum(B)) in seen
    return min(7, mex(seen))
```

The table shows $T(S_d,2)$ and the same entry after omitting one
size. A 7 means **at least seven**. The last column gives the
uncapped value of the blank tree.

| $d$ | Hub | Omit 1 | Omit 2 | Omit 3 | Omit 4 | Omit 5 | Omit 6 | Blank |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 7 | 5 | 4 | | | | | 3 |
| 3 | 5 | 3 | 7 | 7 | | | | 4 |
| 4 | 7 | 3 | 5 | 6 | 5 | | | 5 |
| 5 | 6 | 3 | 7 | 7 | 7 | 7 | | 7 |
| $\ge6$ | 7 | 3 | 6 | 7 | 6 | 7 | 6 | 6 |

Every present head of size $j\le5$ scores $j$, since its omitted
column exceeds $j$. With a size-six head the omitted column equals 6,
so this head scores more than 6. Larger heads score at least their
size. Direct leaves give 0. Taking the first missing number yields
the last column. We need the blank value to equal $d+2$, which
happens **only at $d=5$**. That shape gives equality and has diameter
four, proving the assertion.

## Checks

[Small](lean/Small.lean) through [Select](lean/Select.lean) prove the
three tests for actual board positions. [Cases](lean/Cases.lean)
through [Floor](lean/Floor.lean) prove the count. [Scores](lean/Scores.lean)
checks every entry of the finite table against its recurrence inside
the kernel. [Certify](lean/Certify.lean) and [Initial](lean/Initial.lean)
connect the table to arbitrarily large trees. [Sharp](lean/Sharp.lean)
proves the bound, necessary shape and attainment. [verify.py](verify.py)
independently rebuilds all entries from the uncapped game.
