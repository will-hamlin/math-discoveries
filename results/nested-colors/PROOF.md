# Nested limits on colored counters

## The formula

List the colors from most to least restricted. There are $x_i$ counters of each color. Let $d_i$ be positive integers and $C_i=d_1+\cdots+d_i$. A turn removes a nonzero vector of available counters, with at most $C_i$ taken from the first $i$ colors for every $i$. The last move wins. Limits are fixed even when a color is empty.

For a consecutive block $a$, write $M(a)$ for its number of counters and $C(a)$ for the sum of its increments $d_i$. In computing a suffix by itself, start its cumulative limits from zero. Define

$$
R(\varnothing)=0,\qquad
R(x)=\max_{x=ab,\ a\ne\varnothing}
          \frac{M(a)+R(b)}{C(a)+1}.
$$

Write $L=\lfloor R\rfloor$ and $U=\lceil R\rceil$.

**Theorem.** A board loses if and only if $R$ is an integer. Every play in which a player takes a winning move whenever available lasts **exactly $L+U$ turns**. In particular this is the optimal length when the winner wants to finish as quickly as possible and the loser wants to stall.

For two colors with limits 2 and 4 this reads

$$R(r,b)=\max\left(\frac{r+b}{5},\frac{3r+b}{9}\right).$$

The [puzzle](README.md) has $R=4031/9=447+8/9$, so the length is 895. After the repaint $R=447$ and the length is 894. The point-count strategy in the puzzle uses the second term only on boards where it controls the maximum.

### Computing with integers

Compute $L$ on suffixes from right to left. In the displayed recurrence use $L(b)$ and round every quotient down. For $U$ do the same with $U(b)$ and round up. This works since both roundings commute with finite maxima and rounding the numerator in the same direction before dividing by a positive integer does not change the final rounded answer. With prefix sums this takes $O(n^2)$ integer operations and $O(n)$ stored integers for $n$ colors. The [Python solver](verify.py) implements this version.

## Why a turn cannot skip an integer

Expanding the recurrence expresses $R$ as a maximum over partitions of the list into nonempty consecutive blocks. A partition with blocks $a_1,\ldots,a_m$ contributes

$$\sum_{i=1}^m w_i M(a_i),\qquad
w_i=\prod_{j=1}^i\frac1{C(a_j)+1}.$$

These weights are positive and decreasing. Every move strictly decreases each contribution. The drop on a fixed partition is at most $\sum_i w_i C(a_i)$ by the cumulative limits, since shifting an allowance to a later block can only decrease its weight. More explicitly, expand the weighted sum in cumulative removals with coefficients $w_i-w_{i+1}$, taking $w_{m+1}=0$. With $w_0=1$, the bound telescopes to $1-w_m<1$. Taking maxima shows that every legal move from $x$ to $y$ satisfies

$$R(x)-1<R(y)<R(x).$$

It remains to prove that a noninteger can always move to its floor.

## Constructing a move to the floor

We prove by induction on the number of colors that, allowing the removal of zero counters for this construction, there is a legal cut to a board of value $r=L(x)$. The empty list is immediate.

**Choose a prefix.** Take the shortest nonempty prefix $a$ maximizing $M(a)+L(b)-rC(a)$ over $x=ab$. Write

$$M(a)+L(b)=r(C(a)+1)+t.$$

The rounded recurrence gives $0\le t\le C(a)$. Also $L(b)\le r$. Otherwise extend $a$ by a nonempty prefix $c$ of $b=ce$ attaining the maximum for $L(b)$. The gain increases by at least $(L(b)-r)C(c)>0$.

For any proper split $a=uv$ with $v$ nonempty,

$$M(u)\le rC(u)+t,\qquad M(u)\le (r+1)C(u).$$

Both are immediate for empty $u$. Otherwise shortest maximality gives

$$M(u)+L(vb)-rC(u)<r+t.$$

Subtract this from the chosen equality to obtain $M(v)+L(b)>rC(v)+L(vb)$. The recurrence gives $M(v)+L(b)<(L(vb)+1)(C(v)+1)$. By integrality these inequalities force $L(vb)\ge r$. Substituting into the strict inequality gives the first bound. Using $M(u)+L(vb)<(r+1)(C(u)+1)$ gives the second.

**Remove greedily.** From $a$ remove $t$ counters, starting with the earliest color, taking as many as allowed by the remaining target, the stock and the unused cumulative limit. For any prefix $u$ of $a$, the number taken from $u$ is

$$\min\left(t,\ \min_{u=cd}\{C(c)+M(d)\}\right).$$

This follows by appending one color at a time. The empty prefix contributes zero. For the full prefix $a=cd$, the target is feasible since $t\le C(a)$ and, for proper $c$,

$$t=M(c)+M(d)+L(b)-r(C(c)+C(d)+1)\le C(c)+M(d).$$

Moreover every proper prefix $u$ has at most $rC(u)$ counters left. Indeed $M(u)-t\le rC(u)$, and for $u=cd$ the other possibility leaves $M(c)-C(c)\le rC(c)\le rC(u)$. Independently apply induction to $b$ with its own increments, leaving a suffix of value $L(b)$. These two cuts together satisfy every original cumulative limit.

**Reassemble.** Call the two resulting blocks $A,B$. Then

$$R(B)\le r,\qquad M(A)+R(B)=r(C(A)+1),$$

and every proper prefix $u$ of $A$ satisfies $M(u)\le rC(u)$. The split at $A$ attains $r$. To see no other split gives more, use the following bound.

If $M(A)+R(B)=r(C(A)+1)+q$ and every proper prefix $u$ satisfies $M(u)\le rC(u)+q$, where $q\ge0$ and $R(B)\le r$, then $R(AB)\le r+q$. Induct on the length of $A$. For a split at $A$ the claim is immediate. For a later split $B=cd$, use $M(c)+R(d)\le R(B)(C(c)+1)$ and $R(B)\le r$. For an earlier split $A=uv$, set $q'=q+rC(u)-M(u)\ge0$. Induction on $v$ with allowance $q'$ gives $R(vB)\le r+q'$, which bounds this split by $r+q/(C(u)+1)$. The empty case uses $R(B)\le r$.

Now take $q=0$. Thus $R(AB)=r$. If the original value was nonintegral this cut necessarily removed something, so it is a legal turn.

**Finish the proof.** At an integer value $r>0$ every move goes strictly between $r-1$ and $r$. From a noninteger the only possible integer destination is its floor, and we just constructed it. Induction on the stock gives the losing test. At a losing position every move, and at a winning position every move to a loss, decreases $L+U$ by exactly one. Only the empty stock has value zero.

## All additions that preserve the winner

For nonempty boards put $\delta=(d_1,\ldots,d_{n-1},d_n+1)$. The only nonnegative additions preserving the winner on **every** board are multiples of $\delta$. Each copy adds exactly two turns. In fact it suffices to test just $n+1$ losing boards.

Adding $\delta$ raises every partition's weighted value by $\sum_i w_i C(a_i)+w_m=1$. For necessity test an addition $v$ on the empty stock and on each board consisting of $C_i+1$ counters in color $i$ alone. A partition gives a counter in color $i$ a weight at most $1/(C_i+1)$, with equality exactly when its first block ends at $i$. Indeed the product of the denominators through that color is at least one plus the sum of their increments, strictly greater for two or more blocks. Each test board is therefore losing.

Suppose $v$ passes. Then $R(v)=r$ is an integer. Adding the single-color test to $v$ strictly increases the value by at most one, and the result must be integral. Hence it increases by one. Every prefix $a$ is therefore the first block of some maximizing partition for $v$, so for each split $v=ab$ with $a$ nonempty,

$$M(a)+R(b)=r(C(a)+1).$$

The full split gives $M(v)=r(C(v)+1)$. If $b$ is nonempty, these equalities and $R(b)\ge M(b)/(C(b)+1)$ give $R(b)\ge r$. Conversely take $b=cd$ attaining $R(b)$ and compare the equalities for $a$ and $ac$. They give $R(b)C(c)=rC(c)$, so $R(b)=r$. Thus every proper prefix has mass $rC(a)$ and the final color gets $r$ extra. This proves $v=r\delta$.

## A separate pile can break the symmetry

Add a pile of four plain counters. On a turn either make a color move **or** take any positive number from the plain pile. With red, green and blue limits $2,3,k$ for any $k\ge4$, compare $(2,5,1)$ and $(4,6,k-1)$. They differ by $\delta=(2,1,k-2)$. On their own the two boards are wins of lengths three and five. With the plain pile, the first is a loss and the second a win.

Here is a finite certificate for the entire family. On $0\le r\le4$, $0\le g\le6$, $0\le b<k$ mark the unique losing plain-pile size from zero through four, writing 5 if none exists. To certify the marks, check two conditions for every color board.

1. If its mark is below 5, no color option has the same mark.
2. Each smaller number from zero through four occurs on a color option.

These imply the interpretation by induction. A plain pile equal to the mark offers no move to equality. If smaller, a color move matches it. If larger, reduce the pile to the mark.

For $k=4,5,6,7,8$ the [packed tables](lean/Digits.lean) contain $35(4+5+6+7+8)=1050$ marks. The [Lean checks](lean/Sample.lean) verify both conditions. For $k\ge8$ use the table at eight, leaving blue counts 0 to 4 unchanged, collapsing 5 through $k-3$ to 5, and sending the final two counts to 6 and 7.

* Every small-board move lifts. For a target blue count 6 or 7 add $k-8$ to the target. Otherwise keep the target count. The blue removal grows by at most $k-8$, and red and green are unchanged.
* From a source outside the collapsed band, every move projects to a legal move. For sources at most 4 nothing changes. For the top two sources and a target below 5, the drop shrinks by $k-8$. For a target at least 5, the projected blue drop is at most two and the red-green drop at most three. The projected move remains positive.
* All sources in the collapsed band have mark 5 in the small table. They need only the lifting direction.

This proves the two conditions throughout the larger boxes. The relevant marks are 4 and 5. [Compression.lean](lean/Compression.lean) proves the extension, and [Difference.lean](lean/Difference.lean) proves the result for all $k$.

## What the machine proof checks

[The definitions](lean/Nested.lean) represent each color by its count and $d_i-1$. A weak cut carries unused capacity forward. A legal turn also requires strict total decrease. [Levels.lean](lean/Levels.lean) uses the integer recurrence. [Project.lean](lean/Project.lean) proves the greedy construction, [Duration.lean](lean/Duration.lean) and [Party.lean](lean/Party.lean) establish the lengths and the 2,027-counter puzzle, and [Classify.lean](lean/Classify.lean) proves the exact shift classification and finite test. The formal argument works with integers throughout. The rational expression above is a convenient equivalent description. [Replay instructions](README.md#check-it) and the [axiom audit](lean/Audit.lean) are included.
