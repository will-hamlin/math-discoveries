# When the number of spokes grows

In Graphical Nim a move removes any nonempty set of edges with a
common vertex. Keep all remaining edges. Whoever takes the last one
wins. Let a **value** be the least nonnegative integer absent from the
values one move away, also called the mex. In particular, the empty
board has value zero. A position loses exactly when its value is zero.
The value of two disjoint components is their binary XOR, written
$\oplus$. See the [short proof](../star-kayles/PROOF.md#1-numbers-for-games).

Let $g_s(n)$ denote the value of a star with $s$ one-edge spokes
and one extra path of $n$ edges at the center. The [published
conjecture](STATUS.md) fixes $s$ and increases $n$. We study what
happens when we fix $n$ and increase $s$.

## 1. The two stars

Take a plain star with $s$ spokes and a second star with the same
number of spokes and a five-edge tail. A plain star has value $s$
since every smaller number of spokes is reachable.

**The second player wins exactly for $s=2,6,10,14,\ldots$.**
For odd $s$ take one spoke and the first tail edge together. For $s$
divisible by four take just the middle edge of the tail. In either
case play on the star with the tail.

Here is the small table behind the rule. Set $K(n)=g_0(n)$.
At $n>0$ take the mex of the following three sets.

* $g_r(n)$ for $0\le r<s$ from cutting only short spokes.
* $r\oplus K(n-1)$ for $0\le r\le s$ from removing the first tail edge
  with any number of short spokes.
* $g_s(i)\oplus K(j)$ for $i+j+d=n$, with $d=1$ or $2$ and $i,j\ge0$,
  from removing one edge or a consecutive pair along the tail.

Cutting just the first edge occurs twice. A set counts it once.
For $0\le n\le5$ the recurrence gives the following formulas.

| $n$ | $g_s(n)$ | Exceptions |
| ---: | :--- | :--- |
| 0 | $s$ | None |
| 1 | $s+1$ | None |
| 2 | $s+2$ | None |
| 3 | $s+3$ | $g_1(3)=1$ |
| 4 | $s+4$ | $g_0(4)=1,\ g_1(4)=4,\ g_4(4)=5$ |
| 5 | $s$ plus entry $s\bmod 4$ of $(5,2,0,5)$ | For $s<8$ use $(4,2,0,2)$ |

Index each tuple from zero. For a finite check, substitute into the
recurrence for $s=0,\ldots,31$ in increasing order, with $n$ increasing
inside each row. At both boundaries $b=16,32$, the sets of nonnegative
offsets $g_t(n)-b$ for $t<b$ are

$$
\varnothing,\quad\{0\},\quad\{0,1\},\quad\{0,1,2\},
\quad\{0,1,2,3\},\quad\{0,1,4\}.
$$

The [translation argument below](#5-a-smaller-certificate-for-paths)
therefore applies with shift 16. Each formula itself translates by
16 from $s=16$, proving the table for all $s$. This check uses
[32 rows of six entries](lean/Five.lean). It also works with blocks
of four since the paths that split off here have at most four edges
and their values are at most three.

Two values cancel exactly when they are equal. The table proves
the second-player rule. It also shows that the values attained by
$g_s(5)$ over all $s$ miss precisely $0,1,12$. Its least additive
period is four from eight. Every period must preserve the zero bonus
class $2\bmod4$, and at seven the bonus is 2 instead of the later 5.

## 2. Every winning cut

Only the side with the extra tail can be reduced to a match. Number
tail edges from 1 at the center to 5 at its far end. The following
categories are disjoint. Include **every** row that applies.

| Cut | Condition | Number |
| :--- | :--- | ---: |
| Four short spokes | $s=4,8$ | $\binom{s}{4}$ |
| Two short spokes | $s\equiv3\pmod4$ or $s=5,9$ | $\binom{s}{2}$ |
| Five short spokes | $s\ge13$ and $s\bmod4\in\{0,1\}$ | $\binom{s}{5}$ |
| One short spoke together with edge 1 | $s$ odd | $s$ |
| Edge 2 | $s\equiv1\pmod4$ | 1 |
| Edge 3 | $s\bmod4\in\{0,1\}$ | 1 |
| Edges 4 and 5 | $s=1$ | 1 |

For short spokes alone solve $g_r(5)=s$ with $r<s$ using the table.
For edge 1 and any spokes solve $r\oplus1=s$ with $r\le s$. This
requires $s$ odd and $r=s-1$. For the others, after leaving $i$
edges of the tail attached, solve $g_s(i)=s\oplus K(5-i-d)$ for
$d=1,2$. Only the two lowest bits of $s$ can change. Direct substitution
gives the last three rows. [Wins.lean](lean/Wins.lean) checks all
cases and [Catalog.lean](lean/Catalog.lean) enumerates labeled cuts
without repetitions.

**At twelve.** Cutting only spokes on the tailed side leaves one of

$$
4,3,2,5,8,7,6,9,13,11,10,16.
$$

Cutting edge 1 with any positive number of spokes gives at most
11 because XOR with 1 preserves the range $0,\ldots,11$. Cutting a
single tail edge gives $13,14,12,14,16$ in order. Every consecutive
pair gives 15. Cutting the plain star cannot reach 17. Only edge 3
works. It leaves values $12,14,2$ with XOR zero.

The centers allow $2^s-1$ and $2^{s+1}-1$ nonempty subsets. Add the
four other single edges and the four consecutive pairs. This gives
$3\cdot2^s+6$ distinct moves, or **12,294** at twelve. At eight and
sixteen the winning counts are $1+\binom84=71$ and
$1+\binom{16}5=4369$. For $s\ge13$ an odd count gives at least $s$
wins. A multiple of four gives the middle cut and all five-spoke
cuts. The other sizes lose. Checking $1\le s\le12$ in the table proves
that **twelve is the only positive size with a unique winning cut**.

## 3. One pile and a finite game

Take any finite acyclic impartial game. Number positions $0,\ldots,k$
so each edge $i\to j$ has $j<i$. Mark any subset of its edges **joint**.
At $(i,s)$ you may reduce $s$ to any smaller nonnegative integer, move
along one edge of the game, or do both if that edge is joint. Denote
the value by $f_i(s)$. These rules specify it uniquely by induction
on $i+s$.

Let $H_i$ be the maximum number of game edges on a path starting at
$i$, and $D_i$ the maximum when only nonjoint edges are allowed.
Let $d_i$ count the distinct followers at nonjoint edges.

**Theorem.** For every $i$ and $s$,

$$
s-\min(D_i,d_i)\ \le\ f_i(s)\ \le\ s+H_i .
$$

Furthermore, there are common $a\ge0$ and $p>0$ such that
$f_i(s+p)=f_i(s)+p$ for all $s\ge a$ and every $i$. With
$H=\max_i H_i$ and $D=\max_i\min(D_i,d_i)$ one may take

$$
a+p\le D+2^{(k+1)(H+D)}.
$$

**Range proof.** The quantity $s+H_i$ strictly decreases at every
move. Induction gives the upper bound. For fixed $i$ all values
$f_i(s)$ are distinct because one may always reduce the pile alone.

Put $x=f_i(s)$. If $t<s$ and $f_i(t)>x$, some move at $(i,t)$ must
have reached value $x$ by the mex rule. Reducing the pile alone
cannot do that by distinctness. A joint edge cannot do it either,
since the same resulting position would still be available at $(i,s)$.
The only possibility is a nonjoint edge to $j$ with $f_j(t)=x$.

Apply this observation at $t=s-1$ and induct on $s$ simultaneously
for all positions. If $f_i(s-1)<x$, the previous lower bound increases
by at least one. Otherwise $x=f_j(s-1)\ge s-1-D_j\ge s-D_i$.
The base $s=0$ is immediate. For the other bound, at most $x$ earlier
values are smaller than $x$. Each larger one needs a different
nonjoint follower $j$, since $f_j$ is injective. Thus $s\le x+d_i$.

**Period proof.** Just before computing size $s\ge D$, record for each
$i$ the values already used at smaller pile sizes, keeping only
$[s-D,s+H)$. Store bits relative to the left endpoint. Nothing used
before can reach the upper endpoint. Values below the lower endpoint
are already options at every position by the lower bound and mex.

Compute the new values in increasing order of $i$. Exclude the
position's own used values, the current value of each follower and,
for joint edges, the earlier values of that follower. All operations
above the lower endpoint depend only on the recorded bits and the
new values computed so far. A new value can equal $s+H$, for which
one temporary extra bit suffices. Insert the new values, discard
the leftmost bit and shift. This is a deterministic update of
$(k+1)(D+H)$ bits. Among one more than the number of possible states,
two agree. Equal states give equal relative outputs forever. This
proves the claimed bound, including the zero-width case.

**Application to any finite graph.** The fixed edges still present
give a bit mask $i$. An edge $i\to j$ deletes a nonempty set of
present edges at one vertex. Mark it joint exactly when every deleted
edge touches the chosen root. This is precisely what permits removing
one or more new leaf edges on the same turn. The new leaves are
interchangeable. Only their count matters.

For a core with $e$ edges of which $b$ avoid the root, one can use
$H=e,D=b$ for all $2^e$ masks. Each nonjoint move removes at least
one of those $b$ edges. Both sides of $s-b\le f(s)\le s+e$ are sharp.
A star centered at the root gives the upper equality. A separate
$b$-edge star and an isolated root with $s=b$ new spokes give zero.
Also, for any fixed core **at most one** size can lose, by injectivity.

## 4. The numbers that never appear

For any fixed $i$ at most $H_i$ nonnegative integers are ever missed.
Indeed, take $B$ larger than any proposed finite list of omissions.
The first $B$ distinct values and the proposed omissions must all fit
in $0,\ldots,B+H_i-1$.

There is an exact formula. Suppress $i$ and take any certified onset
$a$ and additive period $p$. Then

$$
\#\{\text{omissions}\}=
\frac1p\sum_{r=0}^{p-1}\bigl(f(a+r)-(a+r)\bigr).
$$

The $p$ values starting at $a$ occupy different residues modulo $p$.
If two had the same residue, translating the smaller value forward
by a suitable number of periods would give two equal values at
different inputs. Therefore each residue has a first representative
$x$ in this block. The infinite tail fills $x,x+p,\ldots$, leaving
$\lfloor x/p\rfloor$ smaller numbers in the residue. The prefix fills
exactly $a$ of these holes. Sum over residues, use that the remainders
are $0,\ldots,p-1$ in some order, and subtract $a$ to obtain the formula.
For example the four offsets $5,2,0,5$ average to three, accounting
for the three omissions in Section 1.

## 5. A smaller certificate for paths

For $n>0$ set $x=g_s(n)$. Since $K(j)\le8$ for every ordinary path,
and $r\oplus K(n-1)$ is an option for every $r\le s$,

$$
s<x\oplus K(n-1)\le x+8.
$$

Consequently $s-7\le g_s(n)\le s+n$, with the upper bound given by
the total number of edges. Both also hold at $n=0$. The lower
constant is sharp by $g_8(34)=1$, checked by a
[second finite grid](lean/Grid.lean). The path bound follows from
[the path calculation](../star-kayles/PROOF.md) with period 12
from length 71. One can verify it by computing through 168. For
$n\ge157$, a cut leaving pieces of total length at least $n-2$
has a piece of length at least 71 to extend by 12. Conversely a cut
at $n+12$ has a piece of length at least 83 to shorten by 12.
Induction equates the two sets of options.

At a boundary $b$ divisible by 16 and each $n\le N$, store

$$
C_n(b)=\{g_t(n)-b:0\le t<b,\ g_t(n)\ge b\}.
$$

Each such set is contained in $[0,n)$. At every $s\ge b$ and $n>0$,
the choices $r\oplus K(n-1)$ for $0\le r<b$ already include the entire
interval $[0,b)$. XOR by a number below 16 permutes each aligned
block of 16. At $n=0$ the star itself has value $s$.

If the sets agree at two boundaries $b,b+P$ for all $n\le N$, then
$g_{s+P}(n)=g_s(n)+P$ for all $s\ge b$ and $n\le N$. Induct on $s+n$.
For cuts that leave fewer than $b$ spokes the cache handles every
option of value at least $b$, with its translated counterpart at least
$b+P$. For later spoke counts use induction. For the cuts detaching
the tail, the range at or above $b$ translates exactly since
$(r+P)\oplus K(j)=(r\oplus K(j))+P$. The same identity and induction
handle the shorter tails. Every smaller number is already present on
the respective side, so the mex translates as well.

Padding all the sets to $N$ bits gives the common bound
$b+P\le16\cdot2^{(N+1)N}$ by pigeonhole. Using their individual
widths gives $16\cdot2^{N(N+1)/2}$ by the same argument. This is
a bound on **some** period. The least period need not be divisible
by 16, as the five-edge example shows.

## 6. Certifying the larger table

[periods.txt](periods.txt) has one row for each length $0,\ldots,2048$.
The period is the least eventual period of $g_s(n)-s$. The onset is the
first $s$ from which that period works. Minimum and maximum refer to
the difference over **all** $s$. Missing counts values never attained.
Joint is the least common multiple of 16 and the periods through the
row. Cutoff is the largest onset through the row.

Two different finite tests give the same table.

1. [sweep.cpp](sweep.cpp) evaluates all lengths at each successive
   spoke count $0\le s<S$ with $S=786432$. For a fixed $s$, the last
   72 possible lengths of the attached part are used directly. Earlier
   lengths only need their value and residue modulo 12, since the
   detached part has length at least 71. Both cut widths are included.
   Values are stored relative to the start of the current block of 16.
   A reversed prefix function suggests a shortest repeating suffix at
   each length. Extend it left as far as equality allows.

   Write $L,T$ for the proposed joint period and cutoff through $n$.
   The program requires $T+L+n\le S$. Thus no entry before $T$ can
   contribute to $C_j(S-L)$ for $j\le n$. Likewise no entry before
   $T+L$ can contribute to $C_j(S)$. The remaining entries match by
   translation through $L$ on the verified interval. Hence the two
   sets agree for every $j\le n$, proving repetition forever by
   Section 5. Each proposed period divides $L$ and holds for a whole
   joint block starting at $T$, with equality also checked back to its
   own onset. The suffix includes at least two proposed periods.
   A shorter eventual period would also hold on that periodic suffix
   by translating forward by multiples of $L$, contrary to the
   shortest period found by the prefix function. Omissions are counted
   using Section 4.

2. [bylength.cpp](bylength.cpp) works in increasing order of length.
   It computes path values directly and visits every split. At length
   $n$ sample the current cache only at multiples of the previous
   joint period past the previous cutoff. Shorter lengths are then
   in the same phase at every sample. If the current cache repeats,
   the translated recurrence for this length repeats forever, since
   all shorter values used for splits already translate. Test divisors
   of the witnessed period on a full block of differences, then move
   left until the first failure. The search cap is 450,000 spokes.

   To count omissions directly, let $m$ denote the number of computed
   entries including one full repeating block. The last possible
   missing value lies below $m+n$ by the residue argument. Append
   $n+16$ terms by translation and count unoccupied integers below
   $m+n+16-7$. No later value can be that low by the sharp bound.

The least period is 2,048 at **every length from 144 through 2,048**.
The largest onset in the file is 427,304 at length 2,048. This gives
a finite range of lengths, with no upper limit on the spoke count.
It leaves the behavior of least periods at larger lengths unresolved.

## 7. What the formal proofs cover

The local [Lean audit](lean/Audit.lean) checks the following statements
using definitions in this directory and the [ordinary path and board
proofs](../star-kayles/lean/Play.lean).

* [Spending](lean/Spending.lean), [Value](lean/Value.lean),
  [Budget](lean/Budget.lean) and [Strip](lean/Strip.lean) formalize
  the finite game, existence and uniqueness, range, omission bound,
  and the finite-state argument with general uniform bounds.
* [Leaves](lean/Leaves.lean) proves both directions of the reduction
  for incidence masks and the recursive loss predicate. [Edges](lean/Edges.lean)
  gives the sharper range from the edge counts and the uniform
  stopping bound $e+2^{2^e(2e)}$ using $b\le e$.
* [StarBounds](lean/StarBounds.lean), [StarShift](lean/StarShift.lean)
  and [Grid](lean/Grid.lean) establish the path range, cache theorem,
  padded stopping bound and the finite witness for sharpness.
* [Five](lean/Five.lean), [Wins](lean/Wins.lean), [Middle](lean/Middle.lean),
  [Subsets](lean/Subsets.lean), [Catalog](lean/Catalog.lean) and
  [Totals](lean/Totals.lean) prove the short formulas, characterize
  the winning cuts, count them without repeats and prove uniqueness
  only at twelve among positive sizes. The count of legal moves uses
  the two centers and the eight extra cuts explained in Section 2.

The sharper unpadded bound and the mean formula are paper arguments.
The two large computations are independent of the formal checks.
Neither the search for prior work nor the diagrams are formal claims.
