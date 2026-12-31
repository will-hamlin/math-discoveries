# A finite formula for a three-pile path and an isolated pile

[Puzzle](README.md) · [Solver](solve.py) · [Sources](STATUS.md)

Write $(b,a,c,d)$ in path order with the isolated pile last. To keep the notation of [the preceding Auxiliary Nim theorem](../auxiliary-nim/PROOF.md) use $G(a,b,c)$ for the value of the path, middle pile **first**. Either end may be chosen as $b$. For economy use the smaller one.

## 1. The target and bounds

A position loses if and only if $d=G(a,b,c)$. From equality no move can leave equality, since a position cannot move to its own value. From $d>G$ lower $d$ to $G$. From $d<G$ the definition of mex supplies an option of value $d$. Induction on the total proves the criterion.

Let $K(0)=0$ and for positive $j$ put $K(j)=2^{1+\lfloor\log_2j\rfloor}-j$. We use three facts proved from the rules in [Game.lean](../auxiliary-nim/lean/Game.lean), [Window.lean](../auxiliary-nim/lean/Window.lean) and [Four.lean](lean/Four.lean).

1. $i+(j\oplus c)\le G(i,j,c)\le i+j+c$, with $\oplus$ bitwise xor. In particular $|G(i,j,c)-i-c|\le j$.
2. $G(i,j,c)=i+j+c$ whenever $i\ge K(j)$. To see this, apply the exact threshold theorem with the end piles exchanged and a bound of $\max(j,c)$. The relevant residue is $j$ itself.
3. For a power of two $M>j$ and any positive multiple $C$ of $M$, $G(h,j,C-1)=h+j+C-1$ whenever $h\ge1$. This is the left edge case of Conjecture 3.

Thus there are at most $j$ middle sizes of interest for end $j$. For $i=0$ the path value is ordinary Nim, $j\oplus c$.

## 2. What to remember

Fix $B\ge b$ and a power of two $M>B$. We use the smallest such $M$ in the code. Cut the $c$ axis into blocks of length $M$. At a positive boundary $C$ consider the question

$$
H_C(i,j,t)\iff
\exists h\le i,\ z<C:\ G(h,j,z)=C+t .
$$

This asks whether lowering the right end into an earlier block, with an optional middle reduction, can produce $C+t$.

For $0\le u<M$, write $G(i,j,C+u)=C+Y(i,j,u)$. The xor lower bound gives $Y\ge i$ since $j<M$. We need queries only for $i<K(j)$ and $t\ge i$. The following observations compress all earlier play.

* For $i=0$ the answer is always no. The old xor values stay below $C$.
* If $t\ge j$, the answer is yes exactly when $t<i+j$. The upper bound excludes larger offsets. When $j\le t<i+j$, take $z=C-1$ and $h=t+1-j$. Fact 3 applies.
* For $t<j$ the only remaining queries have $1\le i\le\min(t,K(j)-1)$. The answers are monotone in $i$. Record the number of initial no answers. This single integer suffices even if the last answer is also no.

Consequently the entire state is one word from a finite alphabet product, of size

$$
N_B=\prod_{j=1}^{B}\prod_{t=0}^{j-1}\min(t+1,K(j))
\ \le\ \prod_{j=1}^{B} j!.
$$

For instance $N_4=48$. The bound counts possible words and can greatly overestimate the number actually visited.

## 3. The matrix formula

Here is a definition of the matrix by finite constraints, using only $B,M$. No game values from unbounded piles enter those constraints.

For each word $s$ from Section 2, consider integer arrays $Y(i,j,u)$ with $0\le j\le B$, $0\le i\le B$, $0\le u<M$ and

$$
i\le Y(i,j,u)\le i+j+u.
$$

Fix the full rows $i\ge K(j)$ at $i+j+u$. In each remaining cell make a list of forbidden integers.

* Include $t$ when the history query decoded from $s$ says yes.
* Include $Y(h,l,v)$ for every legal path move from $(i,j,u)$ to $(h,l,v)$ inside the block. Equivalently $h\le i$, $l\le j$, $v\le u$, one of $l=j$ or $v=u$ holds, and at least one coordinate decreases.

Require $Y(i,j,u)$ to be absent from that list and every integer from $i$ up to but excluding $Y(i,j,u)$ to be present. There is exactly one array satisfying all constraints. Indeed, the dependencies have smaller $i+j+u$. The upper endpoint is always available by the sum bound and the rule for $t\ge j$. For a real block, numbers below $C+i$ are already excluded by the lower bound on the actual mex. The constraints therefore give precisely the actual values.

The next word $s'$ is read off from the array. For each stored query test whether some $Y(h,j,u)=M+t$ with $h\le i$. No earlier block can contribute, because $h+j\le i+j<M$ for the rows queried. Define the zero-one matrix $T$ by $T_{s,s'}=1$ for that successor alone. The vector $w_{i,j,u}$ has component $Y(i,j,u)$ at word $s$.

Compute a separate initial array $Y^0$ with all history queries set to no, including the ones at $t\ge j$. Its successor is the first word $s_1$. For $c=qM+u$ with $0\le u<M$ and $i<K(j)$ the answer is

$$
G(i,j,c)=
\begin{cases}
Y^0(i,j,u),&q=0,\\
qM+e_{s_1}^{\mathsf T} T^{q-1}w_{i,j,u},&q\ge1 .
\end{cases}
$$

Here $e_{s_1}$ is the unit vector selecting the first word. This is a nonrecursive finite matrix formula for arbitrary input sizes. Its dimension depends on the bound on one end. It also yields a rational generating function for each sequence $G(i,j,c)-c$, by summing the matrix powers as a geometric series. The implementation visits only the orbit of $s_1$.

## 4. One common period

Among the first $N_B+1$ positive boundaries, two have the same word. Write them as $C,C+p$. Both are multiples of $M$ and $0<C<C+p\le(N_B+1)M$. The same word gives the same local values and successor, hence

$$
G(i,j,C+u+qp)=G(i,j,C+u)+qp
$$

for every $i\ge0$, $0\le j\le B$ and $u,q\ge0$. The high middle sizes satisfy this identity by the sum formula. [`transport`](lean/Blocks.lean) proves the translation directly by matching options. [`common` and `rays`](lean/Blocks.lean) prove the bounded collision and its consequences.

For fixed $b$, the complete list of losses follows.

* At $a\ge K(b)$ use $d=a+b+c$.
* At the finitely many $a<K(b)$, take each pair $(c,G(a,b,c))$ for $0\le c<C$, and the rays starting at $(C+u,G(a,b,C+u))$ with direction $(p,p)$ for $0\le u<p$.

Thus fixing just one end makes the set in the remaining three coordinates semilinear, meaning a finite union of translates of finitely generated additive monoids. The high region is one translate with directions $(1,0,1)$ and $(0,1,1)$ in $(a,c,d)$. We make no global semilinearity claim as $b$ varies.

## 5. Every winning move

There is a separate-pile win exactly when $d>G(a,b,c)$. Include the destination with that pile reduced to $G(a,b,c)$. A larger target $d$ can also be reached by some path moves, so keep checking the following disjoint cases. In each case require a strict decrease of the total.

* **Change the left end to $j<b$.** For each such $j$, search $0\le i\le a$ in $[d-c-j,d-c+j]$. Keep $(j,i,c,d)$ exactly when $G(i,j,c)=d$.
* **Keep the left end, small middle.** For each $0\le i\le a$ with $i<K(b)$ search $0\le z\le c$ in $[d-i-b,d-i+b]$. Keep $(b,i,z,d)$ exactly when $G(i,b,z)=d$.
* **Keep the left end, large middle.** Take all $(b,i,d-b-i,d)$ with

$$
\max(K(b),d-b-c)\le i\le\min(a,d-b).
$$

The first two ranges follow from the band in Section 1. The third uses the exact sum formula. These cases exhaust the moves by [`wins_iff`](lean/Four.lean). Once a table is available this requires $O((b+1)^2)$ lookups and at most one integer interval. The isolated pile size never enters the table. Reflect the reported destinations back if the path was reversed.

## 6. The two sevens

For $B=24$ a common pair is $C=480$, $p=96$. The [checks](verify.py) test the earlier-value sets at both boundaries and compare the solver with a separate mex calculation. For middle size one and end 24, the least period is 96 starting at 410, in agreement with the [earlier Zushi computation](STATUS.md).

At $c=540$, $G(1,24,c)=559$. For target $d=558$ the only wins are $(17,1,540,558)$ and $(24,1,533,558)$. In the first search the right end is 540. In the second, the lower endpoint is at least 533. Thus every candidate for the two moves is in the common periodic region. Increasing $c,d$ by any multiple of 96 translates the entire search, proving the puzzle for all $t$.

For another scale, set $a=N$, $c=96N+540$ and $d=c+100$ with $N\ge100$. Changing the left end to $j<24$ requires $i$ near $100$, hence in the full rows, giving exactly $i=100-j$. Keeping that end and taking $i<8$ cannot reach $d$. The remaining interval is $76\le i\le N$. There are $24+(N-75)=N-51$ winning destinations.
