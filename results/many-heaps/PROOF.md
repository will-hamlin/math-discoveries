# A uniform eventual law for Auxiliary Nim

## 1. The game and the formula

Let $X$ be a position in a normal-play impartial game of finite depth $s$, the maximum number of moves in any play from $X$. Start a position $(a,X,c)$ with two further heaps. A move is one of the following.

* Reduce $a$ alone.
* Change $X$ to any follower by one move, optionally reducing $a$.
* Reduce $c$, optionally reducing $a$.

The Sprague–Grundy value $F(a,X,c)$ is the least nonnegative integer missing from the values of the options. For ordinary Auxiliary Nim take $X$ to be the list of all ordinary heaps except the last, with ordinary Nim moves. Then $s$ is their sum.

**Theorem.** Fix $S\ge s$ and define

$$
A(s)=1+\left\lfloor (s+1)^2/4\right\rfloor,\qquad
M=2^{\lceil\log_2(S+1)\rceil},\qquad
L=\operatorname{lcm}(1,\ldots,S)
$$

with $L=1$ for $S=0$. Put

$$
D=S+A(S),\qquad
P=M L^D,\qquad
B=M 2^S\sum_{j=0}^{D-1}L^j.
$$

For **every** $a$ and $c\ge B$, set $r=(c-B)\bmod P$. Then

$$
\boxed{F(a,X,c)=c+F(a,X,B+r)-(B+r).}
$$

In addition, $F(a,X,c)=a+s+c$ for all $c\ge0$ when $a\ge A(s)$.

Thus a table of offsets answers every sufficiently large last heap. The table for any particular row can be computed without reaching these worst-case bounds. See Section 5. The least eventual period of the offsets divides $P$ since the remainder on dividing any eventual period by the least one is zero or another eventual period. **Its prime factors are at most $\max(2,S)$.**

## 2. Removing the auxiliary size from the bounds

Every move reduces $a+s+c$, so $F\le a+s+c$ by induction. Increasing $a$ retains all old options and adds the old position, making $F$ strictly increasing in $a$. The offset $F-a$ is therefore nondecreasing. At $a=0$, disjunctive sum with a Nim heap gives $F(0,X,c)=g(X)\mathbin{\mathrm{xor}}c$, where $g(X)\le s$ is the ordinary Grundy value of $X$.

**Reserve.** If $a\ge s$, then $F(a,X,c)\ge c+a$. Indeed, the $c$ values $F(0,X,t)$ for $0\le t<c$ are distinct and below $c+a$. All $a+1$ values $F(i,X,c)$ for $0\le i\le a$ are distinct and avoid those $c$ values by a legal move. They cannot all fit below $c+a$.

Here is the stronger induction that yields the cutoff. Suppose $a\ge s$ and $F(a,X,c)<a+c+s$. Then for some integer $m$,

$$
1\le m\le s,\qquad a+c+m\le F(a,X,c)+1,\qquad a\le(m+1)(s-m).
\tag{1}
$$

The reserve rules out $s=0$. At positive depth choose a follower $Y$ of depth $s-1$. Put $f_i=F(i,X,c)$ and $h_j=F(j,Y,c)$. We adapt the common-value argument for Question 3 credited in [the sources](STATUS.md).

If no $f_i$ with $s\le i\le a$ occurs anywhere in the $h$ sequence, the lists $f_s,\ldots,f_a$ and $h_{s-1},\ldots,h_a$ are disjoint and strictly increasing. By the reserve and upper bound they lie in $[c+s-1,c+s+a)$. Counting gives $a\le 2s-2$, so $m=1$ works.

Otherwise take the largest such $i$ sharing a value $v=f_i=h_j$. We have $j>i$ since a move to $(j,Y,c)$ would otherwise be legal. Since $f_i-i\le f_a-a$, we get $h_j<j+c+s-1$. Induction at $(j,Y,c)$ supplies an integer $m$ satisfying (1) with $j,Y,s-1$.

We need the bound

$$
a\le i+s-1+c+j-v.
$$

If $j\le a$, count the disjoint lists $f_{i+1},\ldots,f_a$ and $h_{j+1},\ldots,h_a$ in $(v,c+s+a)$. If $j>a$, use $v\le i+c+s-1$. Now $j+c+m\le v+1$ and $i<j$ imply

$$
a\le j+s-1-m\le(m+2)(s-1-m).
$$

Also $f_a-a\ge v-i\ge c+m$, giving (1) with $m+1$. This completes the induction. The product in (1) is at most $\lfloor(s+1)^2/4\rfloor$. Since $A(s)\ge s$, the cutoff follows.

## 3. The history of a single row

Order rows $(a,X)$ by rank $a+s$. In column $c$, all options other than earlier columns of this row come from smaller ranks. They include the earlier columns of all rows $(i,X)$ with $i<a$ and the current values on $(i,Y)$ with $i\le a$ for every follower $Y$.

At any multiple $C$ of $M$, columns $c\ge C$ have $F(a,X,c)\ge C+a$. Indeed the xor at $a=0$ stays on the same side of $C$, and increasing $a$ costs at least one unit per step. Before $C$, the upper bound gives $F(a,X,c)<C+a+s$. Consequently just **$s$ marks** matter, one at $z$ if $C+a+z$ has appeared before column $C$, for $0\le z<s$.

Suppose smaller ranks have a common additive period $T$ starting at $C$, both multiples of $M$. Require also that the truth of “$v$ occurred earlier” agrees with that for $v+T$ at the translated column for every $c\ge C$ and $v\ge C+i$ in the lower row with auxiliary size $i$. We prove both properties together.

Compare blocks starting at $C+nT$ for $n=0,1,\ldots$. During a block measure values relative to $C+nT+a$. After $t$ columns, marks are contained in $[0,s+t)$. At the next step, the row chooses the least unmarked place allowed by lower ranks and marks it. At most $s+t$ is needed, by the upper bound. The exclusions from lower ranks are identical from block to block at this step, by the two induction hypotheses. In particular,

> If one block picks $x$ and another picks $y>x$ at the same step, then the second block already had a mark at $x$.

At the end discard the first $T$ places and shift the rest down by $T$. Equal initial states give equal choices and equal next states. Hence the sequence of boundary states reaches a cycle within $2^s$ blocks.

## 4. Why the new period factors are small

Take any two passes on the cycle. At each step their number of common marks increases by at least one. Equal choices add one. With choices $x<y$ the common mark at $x$ is new by the observation above. If the first pass already had $y$ marked, there would be a second new common mark.

Discarding the first $T$ places can lose at most $T$ common marks. Thus after each pair of passes the number cannot decrease. Both states eventually return together, so there is equality throughout. In particular, whenever the choices are $x<y$, **the first pass has no mark at $y$** before this step.

At a fixed step list all choices on the cycle, without repetitions, as $z_1<\cdots<z_k$. In a pass choosing $z_j$, the marks at these places just before that step are exactly the first $j-1$ marks. Just after it, they are the first $j$. In other words, at $z_1$ the new bit is constant 1, and at $z_i$ for $i>1$ the new bit copies the old bit at $z_{i-1}$. All other marks stay put.

Follow this through the entire block, including the zero bits appended and the final shift. Across the cyclic list of passes, each nonconstant output bit copies one of the $s$ input bits. Every cyclic shift of a nonconstant input bit pattern is therefore also one of these $s$ patterns. It has least period at most $s$. Constant bits require no multiplier. Hence **$L$ passes suffice for all bits simultaneously**.

After $2^S$ blocks every row under consideration is on its cycle. Agreement of boundary marks implies agreement at every later step, including all the mark queries above the new lower boundary. The two induction hypotheses are therefore valid for this rank with start $C+2^S T$ and period $LT$. This proof uses only the rank bound, so it applies simultaneously to any number of rows at the same rank.

Start with no rows, $C=0$ and $T=M$. After $D$ rounds we have the claimed $B,P$ for all ranks below $D$. Any remaining row of depth at most $S$ has $a\ge A(S)$, so Section 2 gives the result from the first column.

## 5. Computing one actual law

[The solver](many.py) sorts fixed piles, dropping zeros, and generates their reachable lists. It uses all auxiliary sizes from 0 through the specified one. A step processes lists by increasing total and then increasing auxiliary size.

For each column the solver stores the union of current values through each auxiliary size on each smaller list. Within the current list it accumulates all marks through the current auxiliary size, including values just picked at smaller sizes. These are precisely the two classes of options in Section 3. A bit mask also excludes values below the aligned lower bound. At a boundary, bits below the next usable range are discarded. The resulting tuple of masks determines all future choices relative to the boundary.

When the tuple recurs, the solver first minimizes the repeated word of offsets on the requested row, then extends this period backwards as long as the offsets agree. This terminates by the finite state bound. It can be expensive when many piles are large. The universal bound in Section 1 is independent of this implementation.

For $(a,X)=(1,(2,7,7))$, [the independent calculation](verify.py) uses ordered heaps, including zero heaps, and plain sets of option values. It checks all $2\cdot3\cdot8\cdot8=384$ rows at the aligned boundaries 64 and 160. Their marks agree, proving repetition after 64 with period 96. The [displayed table](README.md) agrees from 24 through 159, and 24 divides 96. The offsets at 23 and 47 differ. Each shift from 1 to 23 fails somewhere on the cycle. This proves both minimality statements.
