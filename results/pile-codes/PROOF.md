# The winning choices form Pascal’s triangle

## 1. The game

Take one counter from each pile in any nonempty selection. Alternatively
take any positive number of coins from an independent bank. Empty piles
cannot be chosen. Whoever takes the last piece wins. Piles are labeled,
so taking the counter from A and leaving B counts as a different move
from taking B and leaving A. Bank coins are interchangeable.

The pile component is slow Moore Nim with the cap equal to the number
of piles. See the [prior work and scope](STATUS.md). Here we count and
identify every winning first move on a family of positions.

Start with $m$ one-counter piles. Adjoin $k$ piles in succession,
each holding one more than the **total** already present. Thus the
added piles have sizes $m+1, 2(m+1), 4(m+1),\ldots$ and the final
total is $T=(m+1)2^k-1$. The bank holds $b$ coins.

**The counting rule.** For $0\le b<T$ there are exactly

$$
\binom{m}{\lfloor b/2^k\rfloor}
$$

winning moves. Choose which $\lfloor b/2^k\rfloor$ of the original
singles to leave. **Each such choice has exactly one winning completion
on the other piles.** Leave the bank untouched. At $b=T$ there is no
winning move. At $b>T$ the only win takes $b-T$ coins.

For instance, use nine singletons and piles 10, 20 and 40. Across the
4,095 nonempty pile selections, each is the winning move for precisely
one bank size. Many different selections can win at the same size.

| Bank | Singles left | Winning starts |
|---:|---:|---:|
| 0–7 | 0 | 1 |
| 8–15 | 1 | 9 |
| 16–23 | 2 | 36 |
| 24–31 | 3 | 84 |
| 32–39 | 4 | 126 |
| 40–47 | 5 | 126 |
| 48–55 | 6 | 84 |
| 56–63 | 7 | 36 |
| 64–71 | 8 | 9 |
| 72–78 | 9 | 1 |
| 79 | — | 0 |
| 80 or more | All, bank move only | 1 |

The counts through 78 sum to $8\cdot2^9-1$. The missing choice would
leave all twelve piles alone.

## 2. What a score means

For a pile position $X$ let $g(X)$ be the least nonnegative integer
missing among the scores of its legal successors, the **mex**. Write
$H(X)$ for the total number of counters. Every move reduces $H$, so the
score exists and $0\le g(X)\le H(X)$ by induction. The empty board has
score zero. A bank on its own has score $b$.

Equal scores lose. Any move changes the score on one side. From unequal
scores one may play on the higher side to reach the lower score by the
mex property. Each turn decreases the total material. Consequently every
winning move is exactly a legal move to equality. A move that raises the
smaller score to match the larger one also wins.

For a list of piles, $g(X)=0$ exactly when all sizes are even. A move
from such a list creates an odd pile. Otherwise taking from every odd
pile makes all sizes even. This is the known outcome test, proved again
in [Parity](lean/Parity.lean) to keep the proof self-contained.

## 3. Adding one large pile

Write $g(X,n)$ for the score with one more pile of size $n$.

**Pair lemma.** If $n\ge H(X)$, then

$$
\{g(X,n),g(X,n+1)\}=\{2g(X),2g(X)+1\}.
$$

This is the [earlier long-chain rule](lean/Pair.lean), specialized
to piles. To see it, induct on $H(X)$ and fix $n\ge H(X)$. Any move
$X\to Y$ has $H(Y)\le n-1$. Playing it with or without taking from
the new pile gives the two scores $2g(Y),2g(Y)+1$ by induction. If
$n=0$, there is no move on $X$ and this part is vacuous.

Every score less than $2g(X)$ now occurs, and neither member of
the pair for $g(X)$ occurs among those moves. Taking only from the
new pile can block at most one member. The mex therefore belongs to
the pair. The same reasoning works at $n+1$. A move from $n+1$ to
$n$ alone forces the scores to differ. This proves the assertion
including the base case.

There are two useful distinctions.

* The quotient rule $\lfloor g(X,n)/2\rfloor=g(X)$ needs only
  $n\ge H(X)$.
* To have the **two decisions** on a new pile of size $N$ cover the
  pair, require $N>H(X)$. Then both $N-1$ and $N$ meet the bound.

## 4. Counting all choices

Temporarily include the empty selection as a bookkeeping device.
Let $A_X(v)$ count the labeled selections that leave score $v$,
including the empty one if $v=g(X)$.

For $N>H(X)$ each selection on $X$ leaves some $Y$ with
$H(Y)\le H(X)<N$. Taking or skipping the new pile supplies both
members of the pair for $g(Y)$, once each. Hence

$$
A_{(X,N)}(2v)=A_{(X,N)}(2v+1)=A_X(v).
$$

Repeat for $k$ successive piles that each exceed the previous total.
They may be much larger. For every target $b$, each selection on the
base leaving score $\lfloor b/2^k\rfloor$ extends in exactly one
way to score $b$. No other base selection extends. This applies
to **arbitrary base piles**, including repeated sizes and zeros.
The actual winning move count is

$$
A_{X}(b)-[g(X)=b]+[g(X)<b],
$$

where $X$ now denotes the whole board and brackets are 0 or 1.
The subtraction removes the empty selection. The addition is the
one possible winning bank move. [Tally](lean/Tally.lean) and
[Bank](lean/Bank.lean) prove these equalities.

For $m$ singletons the score equals $m$, since one can leave any
smaller number. Exactly $\binom mr$ choices leave $r$ singles. The
formal proof uses Pascal's recursion, separating the two possibilities
on the last singleton.

It remains to place the whole board's score. If $g(X)=H(X)=h$, then
$g(X,h)\le2h$, so the pair lemma gives $g(X,h)=2h$ and
$g(X,h+1)=2h+1$. At every step of the specified construction the
score therefore equals the total. This proves the stated formula
for $b<T$, with no bank win or empty choice in that range. When
$b>T$ every pile move leaves a total strictly below $T$. Only the
bank can reach equality. See [Pascal](lean/Pascal.lean).

The strict inequality in the counting step is essential. Start with
one singleton and add a second pile of one. Either counter can be
taken to leave score one. The prediction of one way would fail.

## 5. Which member of a pair comes first?

The pair lemma leaves the order open. The following sharper result
handles all positions with one odd pile. No ordering or separation of
the base is assumed.

**One step short.** Suppose $X$ has exactly one odd pile and total
$h$. Then $h$ is odd and

$$
g(X,h-1)=1,\qquad
g(X,n)=2g(X)+((n-h)\bmod 2)\quad(n\ge h).
$$

We prove the first equality by strong induction on $h$. The score is
positive by the even test. We show that no move leaves score one.

* A move on $X$ alone leaves an even last pile at least as large as
  the new base total. A score of one would force the new base score
  to be zero by the quotient rule. All piles would then be even,
  giving zero.
* Suppose we also take from the last pile. Its new size is $h-2$.
  If we took from two or more base piles, the quotient rule applies
  again. To have score one the new base must be all even. That requires
  taking from exactly the original odd pile, a contradiction.
* If we took from just one base pile together with the last, the
  new base has zero or two odd piles and total $h-1>0$. Take from
  one positive even pile in the first case, or from one of the two
  odd piles in the second. Simultaneously take again from the last
  pile. The result has one odd pile in the base, total $h-2$ there
  and last pile $h-3$. It has score one by induction. Thus the
  preceding position cannot have score one.
* If we took from the last pile alone, take from the original odd
  pile and a positive even pile and again from the last pile.
  This reaches the same inductive situation. If there is no positive
  even pile, the position after the initial move consists of positive
  odd piles $h$ and $h-2$. Taking again from the shorter pile leaves
  a shorter even pile and a larger odd pile. The quotient rule with
  the larger pile added last gives a score of zero or one, and the
  even test excludes zero. This too is a move to one.

When $h=1$ there is no positive last pile to take from. This covers
the base case. At length $h$, playing on the base gives neither
member of the pair for $g(X)$. Taking only from the last pile leaves
one, which is below $2g(X)$ since $g(X)>0$. Hence the smaller member
comes first. Consecutive scores alternate. See [Edge](lean/Edge.lean).

## 6. The parity shortcut and the maximum

If the $k$ largest piles, read from smaller to larger, each equal or
exceed the sum of everything before them, then for $k\ge1$

$$
g(X)=2^k-1
\quad\Longleftrightarrow\quad
\text{the }k\text{-th largest pile is the only odd pile}.
$$

To see this, strip off the largest pile. The quotient rule forces the
remaining score to be $2^{k-1}-1$. For $k=1$ the remaining piles
must therefore be all even, and the largest must be odd to make the
score positive. For $k>1$ the induction hypothesis gives just one
odd pile and an odd total in the remainder. Section 5 gives the
upper member of the pair exactly when the largest pile is even.
Both implications follow. For $k=0$ the analogue is the even test.

If the original $k$ inequalities are **strict**, the weak inequalities
hold after every selection, so there is an immediate recipe for a
target of $2^k-1$. Make only the $k$-th largest pile odd. Take one
from every pile whose parity needs changing. This is a unique selection.
If a pile below these $k$ is odd initially, the starting score is
at least $2^k$ by repeated division. Therefore this is the unique
winning opening at that bank size. [Layers](lean/Layers.lean) and
[Aim](lean/Aim.lean) include the case with no larger piles.

In particular, on a weakly superincreasing list of $d$ positive piles
(each at least the earlier total), the maximum $2^d-1$ occurs exactly
when the smallest is odd and all others are even. These parities force
strict growth. The maximum follows from the $2^d-1$ legal selections.
The necessity statement here assumes the size inequalities. We make
no claim of a general converse without them.

Whenever the growth is strict, **regardless of parity**, the $2^d$
selections including the empty one give all scores $0,\ldots,2^d-1$
exactly once. This follows from Section 4 with empty base and is
proved directly in [Code](lean/Code.lean). The selection with the
original score is the empty one.

For example, the four piles $3,4,10,20$ have total 37 and score 15.
Adding a fifth pile of 36, 37 or 38 gives scores **1, 30 or 31**.
The same jump holds for every nonempty weakly superincreasing base
at its maximum, using a new pile one below the total, at it, or one
above it. See [High](lean/High.lean).

## 7. The two puzzle answers

With seven coins and $k=3$, make the third largest pile the only odd
one. This takes all nine singles and one from 10. The result is
$9,20,40$, of score seven.

With eight coins, Section 4 requires leaving exactly one single and
guarantees a unique choice of large piles per surviving single. It
suffices to check one equality,

$$g(1,9,20,39)=8.$$

The [certificate](lean/Book.lean) supplies four-bit labels for the
$2\cdot10\cdot21\cdot40=16{,}800$ positions in this box. It stores
the largest pile first. [Table](lean/Table.lean) enumerates *all*
legal options, proves the enumeration correct and checks the mex
equations by induction on total size. Each digit is checked by the
kernel. No correctness assumption on the generator is needed.

By [Fibre](lean/Fibre.lean), moving a surviving single among zero
piles does not change the score, and two choices that agree on the
small piles and have the same score must agree on the large ones.
Thus take eight singles, one from 10 and one from 40. The choice
of which single to leave gives exactly nine wins.
[Challenge](lean/Challenge.lean) checks both complete answer sets
and the counts for 7, 8, 39 and the loss at 79.
