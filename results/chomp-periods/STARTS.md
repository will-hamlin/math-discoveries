# Cross out the earlier rows

Here is a reduction of the ordering question in [Brouwer, Horváth, Molnár-Sáska and Szabó, §8.6](https://research.tue.nl/files/1993931/624288.pdf#page=8). The reduction and its converse are proved. **The ordering conjecture remains open here.**

A start is a losing board $(p,p,s)$ in three-row Chomp. Sort the widths that have a start, so $p_1<p_2<\cdots$, and let $s_i$ be the corresponding bottom length. The first widths are $2,5,7,9,12,14,17,19$. Their bottom lengths are $1,3,4,6,8,10,12,13$. Do these bottom lengths always increase?

## A way to predict the next row

Write $f(q,r)$ for the top length in the usual [losing-board table](PROOF.md). Once row $s_j$ reaches column $p_j$, it repeats $p_j$ forever. Keep its entries up to that point.

For the $i$th start let $C_i$ count the earlier rows $s_j$, $j<i$, that used the number $p_i$ before they froze. This uses only information from the earlier starts. It does not require the new row number $s_i$.

**Deletion rule.** Begin with $0,1,2,\ldots$. Cross out $s_1,\ldots,s_{i-1}$. The answer $s_i$ is the number at index $i-C_i$ in the remaining list, with the first index zero.

For instance, width 17 has rank 7. The only earlier frozen row that used 17 is row 8, which froze at 12. Cross out $1,3,4,6,8,10$. The first seven survivors are

$$
0,\ 2,\ 5,\ 7,\ 9,\ 11,\ \boxed{12}.
$$

The required index is $7-1=6$, giving row 12. For width 19 the earlier rows that used 19 are rows 10 and 12. The required index is again $8-2=6$. After crossing out 12 the answer at that same index is 13.

**Exact reversal test.** For consecutive starts,

$$
\boxed{\quad s_{i+1}<s_i\quad\Longleftrightarrow\quad C_{i+1}\ge C_i+2.\quad}
$$

In particular the conjecture is equivalent to the upper bound $C_{i+1}\le C_i+1$ at every step. The counts themselves can decrease.

## Proof from earlier game facts

For a start of width $x$ and row $r$, let $V_x$ be the set of rows $b$ on which $f(q,b)=x$ for some $b\le q<x$. Write $A(x)$ for the number of starts up to and including width $x$, and $F_t$ for the set of rows that froze at widths at most $t$.

We use three facts from the [earlier counting argument](../chomp-growth/PROOF.md) and [its sources](../chomp-growth/STATUS.md). In particular Sheiner's [foundation review](https://github.com/erezsheiner/three-row-chomp/blob/dff3660d25714241db79a414d5a4149c09fbf695/audit/full/CANONICAL-FOUNDATIONS.md#L31) already contains these facts.

1. The set $V_x$ has size $A(x)$. Each earlier column $q<x$ contributes exactly when $D(q)>x$, and no row repeats.
2. All rows in $V_x$ have index below $r$, by propagation from the start.
3. Every row $b<r$ that did not freeze before $x$ belongs to $V_x$. Indeed $f(x,b)>x$, so $x$ occurs in its history. The alternative of an earlier occurrence in column $x$ is ruled out by $f(x,r)=x$, and a start is never a diagonal label.

It follows that for **any** $t\ge x-1$,

$$
V_x\setminus F_t=\{0,\ldots,r-1\}\setminus F_t.
$$

Taking $t=x-1$, exactly $A(x)-|V_x\cap F_{x-1}|=i-C_i$ undeleted indices precede $r$. The row $r$ itself is undeleted. This proves the rule and its uniqueness.

For the next step remove just the selected entry at index $i-C_i$. The entries before it keep their indices. Every entry at or beyond that index in the shortened list is larger than the one just removed. Thus a reversal occurs precisely when $(i+1)-C_{i+1}<i-C_i$, as claimed.

**Arbitrary pairs.** For $x=p_i<y=p_j$, apply the set equality at the common cutoff $t=y-1$. The row $s_j$ has not yet been deleted. It lies below $s_i$ in numerical order exactly when the count of undeleted indices preceding $s_j$ is strictly smaller. Equivalently,

$$
s_j<s_i\quad\Longleftrightarrow\quad C_j-|V_x\cap F_{y-1}|> j-i.
$$

**Two distinct rows would have to skip a value.** If $s_j<s_i$, then $s_j\in V_x\setminus V_y$. A row in $V_y\setminus V_x$ is below $s_j$ and must have frozen before $x$, by fact 3 for $x$. Consequently

$$
|(V_y\setminus V_x)\cap F_{x-1}|=|V_y\setminus V_x|
=j-i+|V_x\setminus V_y|\ge j-i+1.
$$

For neighbors this requires at least two earlier frozen rows which used the larger value and skipped the smaller. One skip really happens. Row 10 used 19 but missed 17 before it froze at 14. The argument does not show that two skips are impossible.

## Records and growth even if the order fails

Let $K_i$ count earlier starts whose row number exceeds $s_i$. Set $L_i=2i-1-C_i$. Then

$$
L_i=s_i+K_i,\qquad \max_{j\le i}L_j=\max_{j\le i}s_j.
$$

Indeed $i-1-K_i$ deleted entries are below $s_i$. Add them to its index $i-C_i$ in the shortened list. This gives the first identity. The $K_i$ earlier larger entries are distinct integers, so one of the first $i$ row numbers is at least $s_i+K_i$. This proves one direction of the maximum identity. The other follows from $s_i\le L_i$. This is the [record test](lean/Records.lean).

The 2005 growth question asks in particular about the slope $\alpha=1+1/\sqrt2$ of the starting rows. For every real $c>1$, the following two assertions are equivalent without assuming that the starts are ordered.

* $s_i=ci+O(1)$.
* $C_i=(2-c)i+O(1)$.

The equivalence also holds with $o(i)$ in place of $O(1)$. In particular the predicted slope for $C_i$ is $1-1/\sqrt2$.

**Finite estimates.** Suppose that on the first $n$ starts we have $|s_i-ci|\le E$. Then $|L_i-ci|\le E$ there too. The lower bound follows from $s_i\le L_i$. For the upper bound use the running maximum and $cj\le ci$ for $j\le i$.

Conversely suppose $|L_i-ci|\le E$ on this prefix. If $K_i>0$, choose the earliest $j<i$ with $s_j>s_i$. Then $i-j\ge K_i$. In the surviving list just before step $j$, the number $s_i$ is still present at an index strictly below that of $s_j$. Its index cannot increase before its own step. Hence

$$
L_i-i+1=i-C_i<j-C_j=L_j-j+1.
$$

The assumed errors yield $(c-1)K_i\le(c-1)(i-j)<2E$. Thus in all cases

$$
|s_i-ci|\le E+\frac{2E}{c-1}.
$$

These [finite estimates](lean/Errors.lean) prove the equivalences. For the second one use that a sequence $e_i=o(i)$ has $\max_{j\le n}|e_j|=o(n)$, by separating a fixed initial segment from the tail. Neither limiting assertion for Chomp is assumed or proved.

## What was verified

[Deletion.lean](lean/Deletion.lean) proves the row selection rule in both directions and the arbitrary-pair test. [Skipped.lean](lean/Skipped.lean) proves the local test, the lower bound on skips and the equivalence between all-width ordering and the adjacent count condition. These are deductions from the earlier game facts. We have no independent priority claim for the underlying counts.

[Python](verify.py) reconstructs 389 rows through width 940 from the earlier rows and checks all 75,466 pairs. The [larger scan](experiment/scan-32768.txt) verifies 13,573 row indices through width 32,768. Among 13,572 consecutive pairs, 1,322 have exactly one skipped row and none has two. The count $C_i$ rose by one 4,299 times, stayed unchanged 8,949 times and fell 324 times. These finite observations do not settle the all-width question. See [reproduction instructions](experiment/).
