# Blue Pins and the limits of a periodicity argument

**Puzzle theorem.** For every positive integer $m$, a row of $120m$
pins has $10m$ legal openings. Exactly one wins. Take pins 31 and 32
of the first block.

**Counterexample.** Repeating the same rule every 120 pins can give a
game whose winner repeats every six lengths but whose game values are
unbounded. Even if we allow every cut, adding a bounded periodic family
of options can produce unbounded values. These two variants test a
possible approach to [Star Kayles](../star-kayles/STATUS.md).
They are our own questions. See the [scope check](STATUS.md).

Sections 1–3 give a short proof for whole blocks. Section 4 gives the
answer at every length by a second calculation. Section 5 treats the
version with every cut allowed.

## 1. What a move leaves behind

Start a row by painting pins 1, 7, 9, 31 and 37 in each block of 120
blue. Use the same positions in a partial block. The others are gray.
Pick any blue pin and remove it alone or with its immediate neighbor to
the right, of either color. A move cannot cross a gap. Paint every pin
to the right in that same piece blue. Gaps never close. The last pin wins.

After a cut, the left prefix keeps its original coloring. The detached
right piece is all blue. A cut there simply takes any pin or adjacent
pair, leaving two all-blue pieces. This is ordinary Kayles. In particular
every nonempty surviving piece begins with a blue pin.

Let $K(n)$ be the value of an all-blue row and $F(n)$ that of the
initially colored row. The value of a position is the least nonnegative
integer missing from its one-move options, written $\operatorname{mex}$.
It is zero exactly when the player to move loses. Independent pieces
combine by bitwise XOR, denoted $\oplus$. One direct proof is that a
move changes exactly one value, so cannot preserve the XOR. For any
smaller target, change a component having a 1 at the highest bit that
must change. Its required new value is smaller and is therefore available.
[Game.lean](lean/Game.lean) proves the mex rule for arbitrary combinations
of the games in this note and identifies the losing positions.

Count the number $i$ of pins left of the cut, starting at zero. Write
$T=\{0,6,8,30,36\}$. For $n\ge 0$ the rule is exactly

$$F(n)=\operatorname{mex}\{F(i)\oplus K(j): i+j+d=n,\ i\bmod120\in T,\ d\in\{1,2\}\}.$$

All lengths are nonnegative. To compute $K$ use the same formula
without the restriction on $i$ and with $K$ on both pieces. For $n\ge71$
the values by residue $0,\ldots,11$ are

$$4,1,2,8,1,4,7,2,1,8,2,7.$$

They never exceed 8, including at shorter lengths. [Ordinary.lean](lean/Ordinary.lean)
checks the path equations through 167 and [lifts by 12](../star-kayles/lean/Lift.lean)
using the fact that in a long row at least one side of a cut is long.
This calculation is independent of the colored and exchange tables.

## 2. Five numbers suffice for whole blocks

Only indices in $T$ modulo 120 can occur as a left prefix length.
Here is the complete formula at those indices, for $b\ge0$.

| $t$ | 0 | 6 | 8 | 30 | 36 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $v_t$ | 0 | 0 | 4 | 1 | 1 |

$$F(120b+t)=8b+v_t.$$

Induct on the length. Write $r$ for the target offset in $T$. A cut
in an earlier block $q<b$ leaves a right piece of length
$120(b-q)+r-t-d\ge82$. Its value is therefore $K(120+r-t-d)$.
Each such block supplies $8q$ XOR each entry of the middle column below.
A cut in block $b$ supplies $8b$ XOR an entry of the last column.

| $r$ | Earlier block, before XOR | Current block, before XOR |
| ---: | --- | --- |
| 0 | 0 through 7, and 12 | Empty |
| 6 | 0 through 7, and 12 | 1, 4 |
| 8 | 0 through 7 | 0, 1, 2, 3 |
| 30 | 0 through 7, and 12 | 0, 4, 5, 6, 7 |
| 36 | 0 through 7, and 12 | 0, 4, 5, 6, 7, 12 |

The middle column takes $v_t\oplus K(120+r-t-d)$ for the ten pairs
$(t,d)$. The last takes $v_t\oplus K(r-t-d)$ when $t+d\le r$.
For example at $r=30$ the six current entries in order are
$4,5,7,6,0,5$. Their first gap is 1.

Each earlier block supplies every integer from $8q$ to $8q+7$, so
every number below $8b$ occurs. Its possible extra entry $8q\oplus12$
has remainder 4 modulo 8. This can never give the proposed answer.
For $r=8$, the only offset where we want remainder 4, that extra entry
is absent. The last column supplies $8b$ through $8b+v_r-1$ and misses
$8b+v_r$. Its own possible 12 also has the wrong remainder. This proves
the formula, including **$F(120b)=8b$**.

## 3. The unique winning move

For a row of exactly $120m$ pins, these are the ten values reached by
playing in the first block, using the previous section with $r=0$.

| Pin number in block | Take one | Take two |
| ---: | ---: | ---: |
| 1 | 7 | 2 |
| 7 | 4 | 1 |
| 9 | 12 | 6 |
| 31 | 5 | **0** |
| 37 | 6 | 3 |

For block $q$, numbered from zero, XOR each entry with $8q$. Only
one entry in the table is divisible by eight. Thus the only way to
reach a multiple of eight from block $q$ is to take pins
$120q+31,120q+32$, and this reaches exactly $8q$. With $q=0$ this
proves uniqueness. There are five blue pins per block, each permitting
both widths, so there are $10m$ legal moves. The [formal proof](lean/Opening.lean)
identifies the unique losing result and [numbers all legal choices](lean/Count.lean).

For $m=1000$ the two pieces left by the winning move have lengths
30 and 119,968. Each has value 1. After any move, play on the side
whose value is now higher and restore the tie. Even if a side splits,
treat all of its descendants as that side.

**More than one row.** Take any list of rows of $120m_i$ pins.
Their total value is eight times the XOR of the $m_i$, since multiplying
by eight shifts the bits three places. If the XOR of the other block
counts is $q$, the chosen row has a winning move exactly when $q<m_i$.
That move is uniquely the pair at $120q+31,120q+32$. This is a
bijection between winning openings and the winning moves of ordinary
Nim on the block counts. Later cuts may leave incomplete blocks.
[Theorem in Lean](lean/Together.lean).

## 4. Every length

For $n=240b+r$, $0\le r<240$, compute $A(r)=F(r)$ directly by
Section 1. Let $D$ be the classes 0 and 2 modulo 6. Then

$$F(n)=\begin{cases}
16b+A(r)& b=0\ \text{or}\ n\bmod6\in D,\\
0 & b>0,\ n\equiv1\pmod6,\\
4 & \text{otherwise}.
\end{cases}$$

Here is a second proof, also the basis of the Lean check. Pair adjacent
blocks, with ten possible prefix offsets $L=T\cup(120+T)$ per pair.
The ten values of $A$ at these offsets, in order, are
$0,0,4,1,1,8,8,12,9,9$. Every one of the offsets is in $D$ modulo six.

Induct on $n$. A cut at offset $t\in L$ of pair $c$ has left
value $16c+A(t)$ by the formula at shorter lengths. Since both
$A(t)$ and $K(j)$ are below 16, the complete option has value
$16c+(A(t)\oplus K(j))$. In the current pair the possible low parts
are precisely the options at length $r$, with mex $A(r)$. In each
earlier pair $j\ge82$, so the low parts are

$$H_u=\{A(t)\oplus K(240+u-t-d):t\in L,\ d=1,2\},\qquad u=n\bmod12.$$

The following short check uses only the twelve path values of Section 1.

| $u$ | What occurs in $H_u$ | First gap |
| --- | --- | ---: |
| 0, 2, 6, 8 | Every value from 0 to 15 | 16 |
| 1, 7 | Zero is absent | 0 |
| 3, 4, 5, 9, 10, 11 | 0 through 3 occur, 4 is absent | 4 |

In the first case every earlier pair supplies its whole interval of
16 numbers. In the other cases the first earlier pair, if present,
already determines the mex. Later pairs cannot change anything below
16. This proves the formula.

* From **68** on, the first player loses exactly at $n\equiv1\pmod6$.
  Length 67 wins, while 73 loses. Every eventual period must preserve
  the sole losing residue, hence is divisible by six. No earlier onset
  works, even with a larger period.
* For $n\bmod6\in D$ we have $F(n+120)=F(n)+8$ from the start.
  The other classes are constant by residue from **108** on. At 107
  the value is 3 and at 227 it is 4.
* Each specified value occurs at an eventually periodic set of lengths.
  The sequence of full values is unbounded, so no common onset and
  period can work for all values simultaneously.

[Colors](lean/Colors.lean) encodes the table. [Offsets](lean/Offsets.lean)
checks both finite mex statements. [Blocks](lean/Blocks.lean) and
[Colored](lean/Colored.lean) prove the formula at arbitrary lengths.
[Schedule](lean/Schedule.lean) checks the sharp cutoffs.

## 5. Keeping every ordinary cut

Could every sequence with the same asymmetric splitting rule as Star
Kayles be bounded, if the remaining options come from a bounded,
periodic list? Here is a counterexample to that stronger claim.

Start a row with a mark at its left end. Take any pin or adjacent pair,
with the left fragment keeping the mark. The detached right fragment
plays ordinary Kayles. Alternatively, if the current marked length is
$83,89,91,113$ or $119$ modulo 120, replace that row by a Nim pile of
any size 0 through 15. From a Nim pile remove any positive number of
stones. The extra options are bounded and periodic from the start.

Write $S$ for the five allowed length classes and $G(n)$ for the
marked value. Then

$$G(n)=\begin{cases}
16+F(n-83) & n\bmod120\in S,\\
K(n) & \text{otherwise}.
\end{cases}$$

Prove the mex equation by induction. If no exchange is offered, a cut
whose left length is outside $S$ is an ordinary option, so misses
$K(n)$. A left length in $S$ gives at least 16, so also misses it.
All smaller values can be reached by ordinary cuts with left length
below 83. Indeed, swap the lengths if either is short. If both are at
least 83, shorten the left piece to a congruent length in $[71,82]$,
adding the difference to the right. The two path values remain
unchanged. The left piece is now outside $S$.

If an exchange is offered, the piles fill 0 through 15. Cuts outside
$S$ also give values below 16. The remaining cuts have left length
$83+i$ with $i\bmod120\in T$. Their values are precisely 16 plus
the options at colored length $n-83$, since XOR with $K(j)<16$
commutes with adding 16. This proves the claim.

Thus every positive marked length wins in isolation, yet
$G(83+120m)=16+8m$. The [exchange proof](lean/Exchange.lean) and
[quantified counterexample](lean/Traded.lean) retain both widths and
every cut position. The example breaks an argument using only bounded
periodic extra options. In the [star problem](../star-kayles/README.md),
the other options must arise from smaller stars and the fixed center.
Our example has no such requirement. Neither variant settles the
published star conjecture or a conjecture about ordinary octal games.
