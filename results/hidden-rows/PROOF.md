# Uniform bounds for three-row Chomp

For a losing board $[p,q,r]$ the elementary bounds give $p\le q+r+1$ and $r<p$. We prove that a fixed positive **fraction** of the bottom length can be saved in the first bound, up to a constant. This in turn puts a lower bound proportional to $p$ on the gap $p-r$.

The main estimate, in the notation below, is

$$
n\le 832\big(q+n+1-f(q,n)\big)+42 \qquad(0\le n\le q).
\tag{1}
$$

We use Liu's idea of comparing demands on the same set of cells. The proof follows the diagonal to row $n$, then follows that row as far as necessary. Two counts cancel. What remains pays for intervals during which a row is active but will eventually freeze. This prevents the saving in (1) from being small. See [earlier work](STATUS.md) for the distinctions between the results.

## 1. Table and basic counts

The poison is at the left end of the top row. Write $f(j,r)$ for the unique positive $y$ making $[y,\min(j,y),r]$ lose when $r\le j$. It satisfies $f(j,r)>r$. The diagonal is $D(j)=f(j,j)$. The [game construction](../chomp-growth/lean/Game.lean) derives the table and the following rule directly from bites.

If $r<y<f(j,r)$ then either $f(t,\min(r,t))=y$ for some $t<j$, or $f(j,s)=y$ for some $s<r$. In fact the position with top length $y$ has a winning move. A top cut would contradict uniqueness, so the move cuts the middle or bottom row.

A column has distinct entries, with its diagonal the largest. A row cannot repeat a value before it freezes. A **start** at $(p,s)$ means $s<p$ and $f(p,s)=p$. This row then stays equal to $p$ forever. Every entry at most its column index is such a frozen value. A row with no start is **permanent**. The [opening facts](../chomp-growth/lean/Opening.lean) imply the following.

* Each positive integer is either a diagonal value or a start width, exactly once. They correspond respectively to a winning middle or bottom bite on the rectangle.
* If $(p,s)$ is a start, then $p<D(j)$ for every $j\ge s$. For $s\le j<p$ the value $p$ occurs at a row strictly below index $s$ in column $j$. This is propagation. For $j\ge p$ use $D(j)>j$.
* The number of starts through $x$ is $A(x)$. The number of diagonal values through $x$ is $M(x)=x-A(x)$. Counting distinct entries in column $x$ gives $D(x)\ge2x+1-A(x)$ since exactly $A(x)$ entries are at most $x$.

The rule extends to positive $y\le r$ when $y<f(j,r)$. A diagonal label $y=D(t)$ then has $t<r$, and a start $y$ has frozen by $j$ in a smaller row. Hence the $j+r$ earlier places give $f(j,r)\le j+r+1$. In particular $D(j)\le2j+1$, so $2A(x)\le x$. Also if $D(i)\le x$ then $2i+1\le x+A(x)$. Counting such indices gives $2M(x)\le x+A(x)+1$, or $x\le3A(x)+1$. Thus the start of rank $i=A(p)$ satisfies

$$
2i\le p\le3i-1.
$$

The last upper bound uses the count at $p-1$. These lemmas are in [Ranks.lean](lean/Ranks.lean).

### Source rows

For a start $(p,s)$ of rank $i$, the earlier columns containing $p$ are exactly the $j<p$ with $D(j)>p$. There are $i$ of them. They use distinct rows below $s$ by propagation and row distinctness. Every earlier row $r<s$ either froze below $p$ or already hosted $p$, by applying the rule in column $p$ at $r$. Consequently $s\le2i-1$.

The first $\lfloor(p+1)/5\rfloor$ starts cannot have hosted $p$. A start of rank $b$ has width $u\le3b-1$ and row $v\le2b-1$. Its entries before freezing are at most $u+v\le5b-2<p$. These early rows lie below $s$ since $p<D(s)\le2s+1$. They are distinct from the $i$ hosts. This gives the useful version of Liu's estimates

$$
i+\lfloor(p+1)/5\rfloor\le s\le2i-1. \tag{2}
$$

Let $I(t)$ count permanent rows $r<t$. Then $2I(t)\le t+1$. Indeed take the least start width $p$ whose source row is at least $t$. Such a width exists by the [row minimum lemma](../chomp-growth/lean/Minima.lean). Every permanent row below $t$ hosted $p$. Every earlier start froze a different row below $t$. Hence $I(t)\le A(p)$ and $I(t)+A(p)-1\le t$. See [Sources.lean](lean/Sources.lean) and [Slots.lean](../chomp-growth/lean/Slots.lean).

## 2. Count the same cells twice

Fix $n\le q$, with $f(q,n)>q$. If this fails then (1) is immediate. For $0\le j<q$ put

$$
h_j=\min(n,j),\quad b_j=f(j,h_j),\quad
B=\{b_j:j<q\},\quad x_r=f(q,r)\ (r<n),\quad X=\{x_r:r<n\}.
$$

The $b_j$ are distinct. Up to $n$ they follow the diagonal. Later they follow row $n$, which has not frozen. A repeat across the two portions would give a legal move between losing boards. Thus $|B|=q$ and $|X|=n$. Let $e=|B\cap X|$ and $L=q+n+1-f(q,n)$. Coverage of every positive integer below $f(q,n)$ gives $e\le L$.

All common labels exceed $q$. Indeed a smaller label in $X$ has frozen at a row $r<n$. It is not diagonal, and if $b_j$ had this label for $j>n$, row $n$ would be a host of a start with source $r<n$, impossible. Since $1,\ldots,q$ all occur, exactly $n$ terms of the two lists combined exceed $q$. See [Path.lean](lean/Path.lean).

Count cells $(j,r)$ with $j<q$ and $0\le r<h_j$ whose value belongs to $B$. Call this count $C$. Define three more counts

$$
\begin{aligned}
W &= \#\{(j,r):j<q,\ h_j\le r<n,\ x_r\le b_j\},\\
H &= \#\{(j,r):j<q,\ r<h_j,\ x_r>b_j\},\\
Z &= \#\{(j,r)\text{ counted in }C:f(j,r)\ge x_r\}.
\end{aligned}
$$

**By column.** Fix $j$. Of the current labels $x_r$, exactly $h_j-H_j+W_j$ are at most $b_j$, where subscripts restrict the counts to $j$. Each of these outside $B$ occurs in column $j$ below index $h_j$, because the earlier history there consists of $b_0,\ldots,b_{j-1}$. Only $h_j-C_j$ places are available. The possible common labels cost at most $e$ and only when $b_j>q$. Thus

$$
C+W\le H+e\,\#\{j:b_j>q\}.
$$

**By row.** For a pair in $H$, $r<b_j<x_r$. Unless $b_j$ is common, the rule at $(q,r)$ forces a previous $f(t,r)=b_j$. The alternative $t\le r$ would give $b_t=b_j$ with $t<j$, impossible. So the forced cell is counted in $C$ and outside $Z$. Different pairs force different cells since the label determines $j$. For each $r$, the exceptions cost at most $e$ and only when $x_r>q$. Thus

$$
H+Z\le C+e\,\#\{r:x_r>q\}.
$$

Adding cancels $C$ and $H$. The two error counts are complementary. We obtain

$$
W+Z \le ne \le nL. \tag{3}
$$

See [Columns.lean](lean/Columns.lean) and [Pool.lean](lean/Pool.lean). The extension from $n=q$ to arbitrary $n$ matters for the bound on shapes beyond the diagonal.

## 3. Active intervals

Put $m=\lceil n/2\rceil$. A row $r$ with a start at $p_r$ is still waiting at $t$ if $r<t<p_r$. Let $P$ count pairs $(r,t)$ of waiting rows and permanent indices $t<m$. The exact count is

$$
P=\sum_{\substack{t<m\\t\ {\rm permanent}}}\big(t-I(t)-A(t)\big).
$$

We claim $P\le W+Z$. Fix a row that will freeze, and consider every index $r<j<\min(m,p_r)$. Its label $y=f(j,r)$ satisfies $j<y<D(j)\le2j+1\le n$. The labels are distinct. Also $p_r<D(r)\le n$, so $x_r=p_r$.

1. If $y=D(i)$ then $r<i<n$. An earlier diagonal at $i\le r$ would block the cell. Because $i>r$, propagation gives $y>p_r=x_r$, so this cell is counted in $Z$.
2. If $y$ starts at $s$, then $r<s<y$. For $s\ge j$ we have $x_s=y<D(j)=b_j$, so $(j,s)$ is counted in $W$. This assignment is injective across all these cells. The pair determines $y=x_s$, which has a unique row in column $j$.
3. Otherwise $r<s<j$, so $s$ is a nonpermanent index in the same interval. Distinct labels have distinct sources. For this fixed $r$ there can be at most as many cases of this type as there are nonpermanent indices in the interval.

After subtracting case 3, the number assigned to $W$ or $Z$ is at least the number of permanent indices in the interval. Sum over $r$. See [Waiting.lean](lean/Waiting.lean).

## 4. Starts that use up the allowance

For a start $(p,s)$ with $p\le n$ put $w_p=(s+1-M(p))_+$, where $v_+=\max(v,0)$. Write $S(t)=\sum_{p\le t,\ {\rm start}}w_p$. Among the $s+1$ indices $j\le s$ at most $M(p)$ have $D(j)\le p$. All the rest count in $W$ at row $s$, since $x_s=p$. Hence $S(n)\le W$.

Two consequences of (2), writing $i=A(p)$, are

$$
10i+2\le4p+5w_p,\qquad 6i\le4s+w_p+2. \tag{4}
$$

For the first use $5s\ge5i+p-3$ and $w_p\ge s+1-p+i$. For the second substitute $p\le5s-5i+3$ into the latter inequality.

**Early widths.** Let $u(t)=(5A(t)-2t)_+$. If $u(t)>0$ then $u(t)-u(t-1)\le5\,\mathbf1_{t\ {\rm start}}-2$. Thus for $t\ge1$

$$
u(t)^2-u(t-1)^2\le 2u(t)\big(5\,\mathbf1_{t\ {\rm start}}-2\big).
$$

This holds also when $u(t)=0$. Telescope through $m$ and use $2u(p)\le5w_p$ at starts to obtain $4\sum_{t<m}u(t)\le25S(m)$. Now $2I(t)\le t+1$ gives

$$
I(t)\le 5\big(t-I(t)-A(t)\big)+u(t)+3.
$$

At the permanent indices below $m$, the left side runs through $0,\ldots,I(m)-1$. Writing $i_0=I(m)$, sum to get

$$
2i_0^2\le20P+25S(m)+14i_0. \tag{5}
$$

See [Payments.lean](lean/Payments.lean) and [Separation.lean](lean/Separation.lean).

**Later widths.** Each of the $m-i_0$ rows below $m$ that eventually freeze has its start by width $n$, since $p_s<D(s)\le2s+1$. Its rank $i$ costs at least $(6i-4m)_+$ by (4). This expression vanishes when $p\le m$ because $2i\le p$. The ranks are distinct positive integers, so the least possible sum of these lower bounds is achieved at $1,\ldots,m-i_0$. Consequently

$$
(m-3i_0)_+^2\le3\sum_{i=1}^{m-i_0}(6i-4m)_+\le3\big(S(n)-S(m)\big).
\tag{6}
$$

The first inequality follows by differencing $(3i-2m)_+^2$ at consecutive integers. See [Late.lean](lean/Late.lean).

## 5. The linear saving

Put $d=(m-3i_0)_+$. Multiply (5) by 3 and (6) by 25. Using (3), $P\le W+Z$ and $S(n)\le W$ gives

$$
6i_0^2+25d^2\le135nL+42i_0.
$$

Since $n\le6i_0+2d$, for $n\ge43$ we have

$$
50(n-21)^2\le50\big(3(2i_0-7)+2d\big)^2
\le77(540nL+294).
$$

The last inequality uses $50(3x+2d)^2\le77(6x^2+100d^2)$, whose difference is $12(x-25d)^2$. If $n\ge832L+43$ the displayed bounds contradict one another. This proves (1), including $n\le42$ by nonnegativity. The [Lean proof](lean/Gap.lean) uses only integer arithmetic at this step.

## 6. The consequences

From (1) we get $832f(q,n)+n\le832(q+n)+874$. In particular $832D(n)\le1663n+874$. If $832x>1663M(x)+42$, this last estimate puts all $M(x)+1$ diagonal entries of indices $0,\ldots,M(x)$ at or below $x$, impossible. Hence

$$
1663A(x)\le831x+42,\qquad
1663D(x)\ge2495x+1621
$$

by $D(x)\ge2x+1-A(x)$. Counting the indices with $D(i)\le x$ in the latter gives $2495M(x)\le1663x+874$, so $2495A(x)\ge832x-874$. No ordering of diagonal values was assumed.

For a start $(p,s)$, (2) now gives $1663s+1579\le1662p$. This holds with $s=n,p=D(n)$ too, by the lower bound for $D(n)$. For any off-diagonal entry in row $r$, the row minimum is the smallest start width with source at least $r$ by [the minimum lemma](../chomp-growth/lean/Minima.lean). Therefore $1663r+1579\le1662f(q,r)$ throughout the triangle. Substitute $p=f(q,r)$ to obtain both [bounds on losing boards](lean/Corners.lean).

**The hidden first bite.** At width $p$, either $D(z)=p$ or $(p,z)$ is a start. In the former case, if $q\ge r>z$, cut the middle row to length $z$. In the latter case cut the bottom row to length $z$ when $q=p$. For $z<q<p$, propagation supplies a unique $b<z$ with $f(q,b)=p$. Cutting the bottom row to $b$ works without knowing $r$. Distinct $q$ require distinct $b$ by row distinctness. If the range of allowed lengths includes $z$, it contains the losing board left by the winning opening of the full rectangle. That proves sharpness of the threshold. Finally $1663(p-z)\ge p+1579$ proves the uniform sufficient condition in [the statement](README.md). See [Hidden.lean](lean/Hidden.lean).
