# Star Kayles and a path attached to a fixed graph

We give the first-player outcome of every star with one extended arm.
We also show that on any fixed graph with a growing path attached, each
**specified** game value occurs at an eventually periodic set of lengths.
These statements are weaker than eventual periodicity of the full value
sequence. We explain exactly what remains to prove in Section 5.

Use $s$ one-edge spokes and a tail of $n$ edges, with $s,n\ge0$. All meet
at a single center. A move chooses a vertex and deletes any nonempty
subset of the edges incident with that vertex. Isolated vertices do not
matter. The player who cannot move loses. See the [source and indexing
discussion](STATUS.md).

## 1. Numbers for games

Let $\operatorname{mex}(S)$ be the least nonnegative integer absent from
a finite set $S$. A position has value the mex of the values of its
options. The empty game has value 0. By induction on the number of edges,
a position loses exactly when its value is 0.

Independent games of values $x$ and $y$ together have value $x\oplus y$,
where $\oplus$ is binary XOR. For completeness, a move changes one value
and cannot keep the same XOR. To reach $z<x\oplus y$, look at the highest
bit where these numbers differ. Exactly one of $x,y$ has a 1 there. If
it is $x$, then $z\oplus y<x$, so a move to this value is available in
the first game. The other case is symmetric. This proves the mex rule.
[Play.lean](lean/Play.lean) proves the underlying inequality by halving
and handles independent components directly.

The most useful special case needs no binary arithmetic. Two equal
values form a loss. After any move, restore equality by playing in the
piece with the higher value. The definition of mex guarantees the move.

## 2. Exactly three kinds of cuts

Write $g_s(n)$ for the star value and $K(n)=g_0(n)$ for the ordinary
Kayles path. When $n=0$ all remaining edges meet at the center, so
$g_s(0)=s$. For $n>0$ take the mex of the union of the following sets.

| Move | Values it reaches |
| --- | --- |
| Cut only spokes | $g_r(n)$ for $0\le r<s$ |
| Cut the first tail edge and possibly some spokes | $r\oplus K(n-1)$ for $0\le r\le s$ |
| Cut one or two consecutive tail edges | $g_s(i)\oplus K(j)$ for $i+j+d=n$, $i,j\ge0$, $d\in\{1,2\}$ |

The third row leaves a tail of length $i$ attached to the center and an
independent path of length $j$. The only duplicate description of a
physical move across these rows is cutting the first tail edge alone.
A repeated option does not affect a mex. In counting moves we omit
$d=1,i=0$ from the third row.

This is exhaustive. A leaf offers only its own edge, an internal tail
vertex offers its two edges separately or together, and the center
offers all its nonempty subsets. Each step reduces the number of edges.
[Grundy.lean](lean/Grundy.lean) constructs and proves uniqueness of the
values determined by this recursion. The Lean game uses this description
by components. The correspondence with incident edges is the preceding
argument. [verify.py](verify.py) separately builds the labeled graph.

## 3. Proving an infinite repeat from a finite table

Suppose we propose a common period $p>0$ and an onset $m$ for rows
$0,\ldots,k$. Suppose also that the path repeats with period $p$ from
$a$. A smaller path period dividing $p$ works. Repeat the proposed
rows forever. Check their mex equations up to and including

$$N=m+a+2p+1.$$

This test includes the path itself. For the path alone one may take
$m=a$. For any $n\ge m+a+p+2$, compare moves at $n$ and $n+p$.

* The first two rows of the table agree immediately by periodicity.
* To move a cut from $n$ to $n+p$, at least one of $i\ge m$ or $j\ge a$
  holds. Add $p$ to such a length. Both component values are preserved.
* In the reverse direction, at least one of $i\ge m+p$ or $j\ge a+p$
  holds. Otherwise $i+j\le m+a+2p-2$, too short for the longer board.
  Subtract $p$ from an eligible length.

Thus the two option sets are equal. By induction the proposed table
satisfies the recursion at every length and is the unique solution.
Equivalently, compute actual rows through $N$ and verify agreement at
shift $p$ on the whole overlap starting at $m$. Repeating those rows
gives the same certificate. Extra checked columns are harmless.

[Run the general proof](lean/Lift.lean) with $m=a=71$ and $p=12$ for
the path. Its values never exceed eight. Starting at 71 the path values
by residue $0,\ldots,11$ are

$$4,1,2,8,1,4,7,2,1,8,2,7.$$

For the eight rows $s=0,\ldots,7$, take $m=286$, $a=71$ and $p=12$.
Here $N=382$. [Data](lean/Data.lean) gives the proposed entries in
six-bit fields and [Test](lean/Test.lean) encodes the option sets by
bits. [Checks](lean/Checks.lean) joins consecutive blocks of 16 cases,
with a shorter final block. [Rows](lean/Rows.lean) proves every case
by kernel reduction. The [independent program](verify.py) regenerates
the entries and reads the packed fields back.

| Spokes | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Earliest onset of the value period | 71 | 70 | 152 | 141 | 142 | 286 | 286 | 215 |

[Least.lean](lean/Least.lean) checks these onsets and proves that every
eventual period on these rows is a positive multiple of 12. The outcome
may settle much earlier than the full game value.

## 4. Every winner and the gap at 58

[Read off the zeros](README.md#the-losing-positions) of the eight rows.
[Winner.lean](lean/Winner.lean) and [Six.lean](lean/Six.lean) check the
list and its consequences. No further rows can lose. If $s\ge8$ and
$n>0$, cut the first tail edge and leave exactly $K(n-1)$ spokes.
The two resulting values are equal. With $n=0$ simply remove every
spoke. Also, for any fixed tail length at most one spoke count can lose,
since a larger losing star could move to a smaller one.

At six spokes, the only losses are $34,43,46$ and $70+12t$ for every
integer $t\ge0$. The last missed term is 58. From 59 the losing
lengths are exactly those congruent to 10 modulo 12. No earlier onset
can work even with a longer period. An eventual period has to preserve
the single losing residue, and 58 plus any positive multiple of 12 loses.

At 58, cutting the first tail edge and any two spokes leaves a star
of value four and a 57-edge path, also of value four. To see that these
are all the winning cuts, the first six rows have no zeros at 58.
Only $r=4$ works in the second family. For the third family compare
$g_6(i)$ against $K(57-i)$ for $0\le i\le57$, and against $K(56-i)$ for
$0\le i\le56$. No pair is equal. [FiftyEight.lean](lean/FiftyEight.lean)
checks each comparison and enumerates the masks of winning center moves.
There are $2^7-1=127$ center moves, 57 other single edges and 57
adjacent pairs. The $\binom{6}{2}=15$ winning moves are among these 241.

## 5. A fixed graph with one growing path

Here is a separate theorem that needs no numerical bound on the full
values. Fix a finite graph with a distinguished vertex. Adjoin a path of
$n$ edges at that vertex. For every **fixed** nonnegative integer $v$,
the set of $n$ giving value $v$ is eventually periodic. In particular,
the winner eventually repeats.

Include every subgraph obtained by deleting some of the original edges,
retaining the root even if it becomes isolated. There are finitely many.
Order them by edge count. Write $g_H(n)$ for the value at core $H$.

1. A move on core edges alone gives $g_{H'}(n)$ with $H'$ earlier
   in the order.
2. Removing the first path edge at the root, possibly with some incident
   core edges, gives $c\oplus K(n-1)$. Here $c$ ranges over a fixed
   finite set of remaining core values.
3. A path move gives $g_H(i)\oplus K(j)$ as before.

Choose a power of two $B>\max(v,8)$. Keep each value below $B$ exactly,
and replace everything else by one overflow symbol. XOR by a number
below $B$ cannot bring a value at least $B$ below $B$. Consequently the
three types of moves determine the new truncated value from truncated
data alone. To compute a new column, process the cores in order.

For $n\ge73$, just before computing length $n$, store the following.

* The residue of $n$ modulo 12.
* For each core, its previous 72 truncated entries.
* For each core and each residue modulo 12, the **set** of values below
  $B$ already seen at indices $i\le n-73$ in that residue.

Indeed, for an older $i$ the detached path has $j=n-i-d\ge71$ even
for $d=2$. Its value depends only on the stored residues and $d$. All
recent cuts can be computed directly. To advance, move the oldest of
the 72 entries into the appropriate set and append the new entry.
There are only finitely many possible records, and the next record
is determined by the present one. A repeat therefore forces all later
records and truncated outputs to repeat. The argument gives an algorithm
even when its size makes it unattractive for computation.

[Memory](lean/Memory.lean), [Window](lean/Window.lean) and
[Fixed](lean/Fixed.lean) prove this implication from the three-part
recurrence for a finite numbered family. The graph-to-recurrence
argument is given above. [Consequences](lean/Consequences.lean)
specializes the formal result to stars. In particular, for one fixed
star, **boundedness of the full row is equivalent to eventual
periodicity**. If the row is bounded, choose $B$ above its bound. In
the reverse direction any eventually periodic sequence has a finite
initial segment and a finite period.

The period from this proof can be chosen divisible by 12 because the
record includes the current residue. This fact alone gives no lower
bound on the least period. The original conjecture asks about the full
value for every fixed star. Proving each value separately periodic
does not settle it. The periods and thresholds can depend on $B$.

## 6. The larger finite certificates

[The first 77 rows](verify.py) are checked with the direct formula of
Section 2 through $n=667$. Take $m=498$, $a=71$, $p=48$ in Section 3.
Each of the first 76 rows has least period 12. At $s=76$ the period
is 48. The [48-entry block](period.png) contains the number 110 just
once, so no proper divisor works.

[The longer table](periods.txt) records the least period, earliest
onset, minimum and maximum of each full row through 4,096 spokes. Two
C++ calculations check it. These numerical certificates beyond seven
spokes are separate from Lean.

* [bands.cpp](bands.cpp) works one spoke count at a time. For the
  current $s$ it can forget every value below $b=16\lfloor s/16\rfloor$.
  The second move family already contains every such value, since
  $r\mapsto r\oplus K(n-1)$ permutes each aligned group of 16. A
  mask for each length holds the earlier center choices. When $b$
  increases by 16 the masks slide by 16. Tail cuts use the recent
  entries directly and the permanent contributions of older ones
  grouped by residue. A full mask causes the program to fail. It
  never clips a computed value. The common test uses $p=23040$ and
  $N=420000$. The latest onset is $354740$, for which the required
  margin is $354740+71+2(23040)+1=400892$.
* [cross.cpp](cross.cpp) works one tail length at a time. It builds
  the center choices anew and checks that the skipped lower words
  are filled. It computes the sets
  $H_s(m)=\{g_s(i)\oplus K(j):i+j=m\}$ and reuses the last one.
  The path-cut options are $H_s(n-1)\cup H_s(n-2)$. The direct part
  loops over short detached lengths. Each prefix of rows has its own
  joint period, the least common multiple of the proposed periods
  including 12, and its own largest onset. Once a prefix is certified,
  later entries of those rows can be read from the proved cycles.
  This is valid by induction on the row index.

For either program, a smaller eventual period induces a shift symmetry
of a repeated block. Such symmetries are closed under composition and
inversion, so the least positive shift divides the block length.
The first program checks proper divisors. The second excludes the shift
$d/q$ for each prime divisor $q$ of the claimed least period $d$.
If a proper divisor worked, one of those shifts would work as well.
For onset $a>0$ both check the failure at $a-1$. No larger multiple can
repair it. If a multiple worked earlier, one could translate any pair
of entries forward by that multiple repeatedly until the shorter
period applies, then translate the equality back.
