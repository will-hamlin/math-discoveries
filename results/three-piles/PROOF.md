# The extra counter that takes your win away

## 1. The challenge

Three piles contain 3, 4 and 6 counters. A separate bank holds six coins.
Each turn, choose **one** rule.

* Take exactly one counter from each of any nonempty selection of piles.
* Take as many bank coins as you like, at least one.

Last move wins. You have a unique winning start. Add one counter to the
last pile and every first move loses. Add one more and a different
winning start appears.

| Piles | Bank | Only winning start |
|---|---:|---|
| 3, 4, 6 | 6 | Take five coins. |
| 3, 4, 7 | 6 | None. |
| 3, 4, 8 | 6 | Take one counter from the last pile. |

**The same three answers work at any scale.** Choose a positive odd $a$
and an even $b>a$. Use $a,b$ for the first two piles. Start the last one
at $a+b-1$, then try $a+b$ and $a+b+1$. Keep the bank at six.

This is slow Moore Nim on three piles with cap three, played alongside
an ordinary Nim pile. [Gurvich, Heubach, Ho and Chikin, INTEGERS 20
(2020), G3](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7)
give formulas for cap two in Theorem 1 and the zero test for our game
in Theorem 2. Allowing a move on all three piles matters. In slow
**exact** Nim the number of selected piles is prescribed, another rule.
The same three-pile game occurs on three paths growing from an already
marked dot in [LinkStones](https://arxiv.org/pdf/2612.31793v1#page=12).

## 2. Why matching works

Label a position by the smallest nonnegative integer absent from its
immediate followers, the **mex**. This is its Sprague–Grundy value.
A finished game has value zero. A bank of $k$ coins has value $k$.
For the three piles write $g(a,b,c)$.

A turn must change the number on the chosen side. Every smaller number
is reachable, though larger ones may be reachable too. Hence equality
of the two numbers loses. When they differ, restore equality by moving
on the larger side. When they agree, your opponent can restore equality
after any move. Total material decreases at every turn, so the process
terminates at two zeros. The proof also shows that **all** winning moves
are exactly the ones that leave equal numbers, including moves that
raise the smaller number.

Here is the complete opening calculation. Each column gives the value
left after taking one from every pile named. A, B, C are the three piles
in order. The last column is the smallest omitted number.

| Start | A | B | AB | C | AC | BC | ABC | Start value |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3, 4, 6 | 0 | 5 | 3 | 5 | 3 | 4 | 2 | **1** |
| 3, 4, 7 | 1 | 4 | 2 | 1 | 0 | 5 | 3 | **6** |
| 3, 4, 8 | 0 | 5 | 3 | 6 | 1 | 4 | 2 | **7** |

The first two rows have no 6 among the replies. The bank can be cut to
one in the first row. In the middle row the sides already match. Only
C leaves 6 in the last row.

## 3. The simple upper-end rule

Sort arbitrary nonnegative pile sizes as $a\le b\le c$. Since there
are at most seven moves, the value is at most seven. In fact,

$$g(a,b,c)=7\quad\Longleftrightarrow\quad
a\text{ odd},\ b,c\text{ even},\ c>a+b,$$

$$g(a,b,c)=6\quad\Longleftrightarrow\quad
a,c\text{ odd},\ b\text{ even},\ c\ge a+b.$$

These are consequences of the full rule below. They give a mental
test even on very large numbers. With seven bank coins and a value of
seven on the piles, the second player wins. With a value of seven
on the piles and any smaller bank, precisely one pile selection wins.
All seven choices have to give distinct values from zero through six
for seven to be missing.

To see the three-board claim for every odd $a<b$ and even $b$,
the formula below gives 1 at $c=a+b-1$. Here $u=1$ and $j$ is odd.
The two displayed tests then give 6 and 7 on the next two boards.
A reply worth six must have odd, even, odd sizes after sorting, and
the largest must be at least the sum of the others. In particular
the sum of the three remaining piles must be even.

* On the first and last boards the original sum is odd. A reply worth
  six must therefore take from one or three piles. Taking from A leaves
  all three even. Taking from B leaves the smallest two odd, including
  the case of a tie. Taking from all three leaves an even smallest pile.
  Taking from C works on the last board. On the first it leaves a
  largest pile smaller than the sum of the others if $a>1$. When
  $a=1$, the new largest is the even pile B, so it fails there too.
* On the middle board no reply can keep its value. A bank move cannot
  keep a bank of six either.

This proves uniqueness, including $a=1$. See the [bank proof](lean/Bank.lean).

## 4. All eight values

Sort first. Write

$$i=c-b,\qquad j=b-a,\qquad u=a+b-c,\qquad v=3a-b-c=u-2j.$$

The following recipe uses a bounded number of additions, subtractions,
comparisons and remainders. It works with empty piles too.

**When $u\le0$**, take the base from this table.

| | $b$ even | $b$ odd |
|---|---:|---:|
| $a$ even | 0 | 2 |
| $a$ odd | 6 | 4 |

Add the parity of $-u$, meaning 0 for even and 1 for odd. Only if
$a=b$ is odd and at least 3, flip that last bit before adding it.
For example, $(3,3,6)$ has base 4 and takes the flipped bit 1, giving 5.

**When $u>0$**, put $p=j\bmod 2$. Read one row using $u\bmod4$.
Conditions within an entry are in order.

| Remainder | Condition | Value |
|---:|---|---|
| 0 | $i$ odd | $4-p$ for $v>0$, otherwise $5-p$ |
| 0 | $i$ even | 0 if $p=0$. Otherwise 3 for $v>0$, else 2 |
| 1 | $p=1$ | 1 |
| 1 | $p=0$ | 2 for $v>1$, 3 for $v<1$. At $v=1$ use rule A |
| 2 | $i$ odd | $3+p$ for $v>0$, otherwise $4+p$ |
| 2 | $i$ even | 0 if $p=0$. Otherwise use rule B |
| 3 | $p=0$ | 1 |
| 3 | $p=1$ | 2 for $v>0$, otherwise 3 |

* **Rule A.** Give 2 if $i$ is odd. Otherwise give 4 except at
  $(1,1,1)$, where the answer is 3.
* **Rule B.** Give 2 if $v<0$. Give 5 if $v$ is 0 or 4, except at
  $(2,3,3)$, where the answer is 4. All remaining cases give 4.

Every entry for $u>0$ is at most 5. The other table gives the
upper-end tests in Section 3. The [calculator](piles.py) follows the
tables. The [Lean function](lean/Formula.lean) clips large arguments
before using them. In particular, it stores $v$ as
$\min(6,\max(0,v+1))$.

## 5. Why 3,654 checks cover infinitely many triples

Here is a proof by a finite local check and five reductions. There is
no extrapolation from a run of matching values. We check the equation
that **defines** the values, including every move at the boundary.

In a sorted triple, subtract $p,q,r$ from the three entries, with each
decrement 0 or 1 and at least one 1. Keep only sorted, nonnegative
results. This preserves all possible labels. Only a tie can put entries
out of order, and taking from the earlier copies of tied piles gives
the same sorted result. [Labels](lean/Labels.lean) and [Mex](lean/Mex.lean)
justify this for three independently named piles.

Call the proposed formula $f$. At $(a,b,c)$ check

$$f(a,b,c)=\operatorname{mex}
\{f(a-p,b-q,c-r): (p,q,r)\text{ is kept}\}.$$

For $0\le a\le b\le c\le26$ there are $\binom{29}{3}=3654$ checks.
[Box](lean/Box.lean) proves them by reduction inside the Lean kernel.
[verify.py](verify.py) repeats them using all labeled moves. A direct
version of the finite check is this.

```python
for c in range(27):
    for b in range(c + 1):
        for a in range(b + 1):
            have = set()
            for p, q, r in product((0, 1), repeat=3):
                x, y, z = a-p, b-q, c-r
                if p+q+r and 0 <= x <= y <= z:
                    have.add(f(x, y, z))
            assert f(a, b, c) == mex(have)
```

Now take $c>26$. In the following table the conditions are tested
**before** reducing. A reduction subtracts the displayed triple.
It preserves the whole local check, both the proposed value and the
value after every kept decrement.

| When | Subtract |
|---|---|
| $u\le-4$ | $(0,0,2)$ |
| $a\ge6$ and $i\ge4$ | $(2,2,4)$ |
| $v\le-7$ and $j\ge4$ | $(0,2,2)$ |
| $v\ge12$ | $(4,4,4)$ |
| $j\ge4$ and $u\ge9$ | $(4,6,6)$ |

**Why each reduction works.** The decrements change $a,i,j$ by at most
one, $u$ by an amount in $[-2,1]$ and $v$ by an amount in $[-3,2]$.
Both before and after a reduction the same decrements are kept, since
each gap being reduced still leaves at least two and each reduced
smallest pile stays positive. The parities of $a,b,i,j$ are unchanged.

1. The first reduction keeps $u\le0$ even at the neighboring positions,
   and changes it by two. The base and the exceptional flip are unchanged.
2. The second keeps $u,v,j$ fixed and changes $i$ by two. The smallest
   pile stays at least three even after a move, and $i$ stays positive.
3. The third keeps $u$ fixed and increases $v$ by four, leaving it
   strictly negative even after any decrement. The first gap stays positive.
4. The fourth decreases $v$ and $u$ by four. At every neighbor the
   reduced $v$ is still at least five and $u\ge v$. The gaps stay fixed.
5. The last keeps $v,i$ fixed. It decreases $u$ by four but leaves
   it at least three at every neighbor, and the first gap stays positive.

These checks cover the small exceptions too. The [five Lean proofs](lean/Shrink.lean)
use the clipped inputs of the table and prove equality term by term.

**Why some reduction always applies.** In their absence,
$u\ge-3$, $v\le11$, and either $a\le5$ or $i\le3$.
If $j\le3$, then $u=v+2j\le17$. If $j\ge4$, then $v\ge-6$ and
$u\le8$, hence $2j=u-v\le14$. In either case $c=u+2i+j$.
For $i\le3$ the two bounds on $c$ are 26 and 21. If $a\le5$,
then $i=a-u\le8$ and $c=a+i+j\le20$. This contradicts $c>26$.

The largest pile strictly decreases at each reduction. Thus every
local equation holds by [descent](lean/Reduce.lean). Finally, induction
on $a+b+c$ shows that the local equations have only one solution,
because the numbers at every successor have already been determined.
This proves the formula for every triple and, by the matching argument,
the winning strategy for every bank.
