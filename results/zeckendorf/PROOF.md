# Longest plays in the generalized Zeckendorf game

## Rules and theorem

Write $W_0=1$. To make $W_{i+1}$, take $c$ copies of each $W_u$ for $\max(0,i-k)\le u\le i$, plus one extra $W_0$ if $i<k$. The integers $c,k$ are positive. A board is a finitely supported sequence of nonnegative counts. We use zero-based indices throughout.

* $C_i$ replaces the inputs of that recurrence by one coin at $i+1$.
* $S_j$ consumes $c+1$ coins at $j$ and creates one at $j+1$. For $j<k$ that is all. For $j=k$ it also returns one coin at zero. For $j>k$ it returns $c$ coins at $j-k-1$.

Here $C_0=S_0$ is a single move. We call it a split. All other combines have $i>0$. A board is **stable** if every count is at most $c$. Thus it has no split.

**Theorem.** From any finite board, repeatedly split any eligible box, using the least legal combine when stable. Stop when stuck. Every play produced this way is longest. Every longest play has the same move multiset and can be reordered to any such play. All complete initial split phases give the same stable board and the same split multiset.

### Termination

Assign weight $w_u=2u+4+\mathbf1_{u=1}$ to a coin at $u$. A combine with $i>0$ uses at least one coin each at $i-1,i$, and $w_{i-1}+w_i>w_{i+1}$. For a split with $j\le k$, the inequality $2w_j>w_{j+1}+\mathbf1_{j=k}w_0$ follows directly, including $j=0,1$. For $j>k$, each of the $c$ coins sent back loses at least three weight units while the coin sent up gains two. The strictly decreasing nonnegative integer weight bounds the length, so there is a longest play.

### The exchange for a split

Use the move symbols also for their change vectors. Direct subtraction of recurrence windows gives

$$
S_j=C_j-C_{j-1},\qquad C_{-1}=0.
$$

In particular the extra unit returned at $j=k$ accounts for the last truncated window.

Suppose $S_j$ is legal. A longest play cannot start with a combine $C_i$ that consumes at $j$. If it did, replace it by

$$
S_j,S_{j+1},\ldots,S_i,\quad\text{then }C_{j-1}\text{ if }j>0.
$$

Every intermediate box through $i$ already has at least $c$ coins and receives one more. For the last move when $j>0$, the board just before it equals the desired final board minus the vector $C_{j-1}$. The desired board has at least one coin at $j$ because $C_i$ took only $c$ there. Hence the subtraction removes the one output coin of $C_{j-1}$ and restores every input. That move is legal too. Telescoping gives exactly the old destination in strictly more steps, since $i>0$.

Now follow a longest play to the first consumption at $j$. It must occur, since otherwise a split could still be appended. By the previous paragraph applied to the remaining longest suffix, this consumption is $S_j$. It can be brought to the front. All earlier moves consume elsewhere, so they keep the split legal and remain legal after it. The change vectors commute.

This last argument also proves uniqueness of the split phase on its own. Given two complete split phases, bring the first split of one to the front of the other, then induct on the remaining length. A stable board allows neither phase to continue.

### The exchange for a stable board

On a stable board $x$, a legal $C_i$ requires $i\ge k$ and a full window of $k+1$ consecutive counts equal to $c$. Fix the least such $i$. We prove by induction on the length of a longest play that it can be reordered to start with $C_i$.

Suppose the play starts with $C_j$ for $j>i$. If $j\le i+k+1$, the two windows overlap or touch. The entire window ending at $j-1$ is full. We could use $C_{j-1},S_j$ in place of $C_j$ by the difference identity, gaining a move. Therefore $j>i+k+1$.

Let $t\ge j$ be the end of the full run starting at $j$. By the split exchange on successive suffixes, the play can be reordered to begin

$$
C_j,S_{j+1},\ldots,S_t.
$$

This prefix has net change $C_t$. The board is again stable because $x_{t+1}<c$. The prefix leaves all boxes through $i+1$ undisturbed, so $i$ is still the least legal combine. By induction bring $C_i$ to the front of the remaining play. It now commutes past the prefix. This proves the stable-board exchange.

At each step the prescribed next move can thus be brought to the front of **any** longest play. Induction gives the whole policy play with exactly that multiset. This proves the theorem, including the factorization for any choice of initial split phase.

## Computing the answer

For a start of $n$ units we can skip the individual moves. Write $A_i=c\sum_{u<i}W_u$, the capacity below $i$ in a stable board.

### Lazy digits

For $n=0$ the game is empty. Otherwise take the least $h$ with $A_{h+1}\ge n$. With remainder $R=n$, visit $i=h,\ldots,0$ and set

$$
a_i=\max\left(0,\left\lceil\frac{R-A_i}{W_i}\right\rceil\right),
\qquad R\gets R-a_iW_i.
$$

These are precisely the digits after splitting to stability. To see this let $P_i$ be the value strictly below $i$. During pure splitting the following implication holds for every $i$.

$$
\text{A coin exists at or above }i
\quad\Longrightarrow\quad
P_i\ge A_i+1-W_i .
$$

It holds initially. A split at $j$ weakly increases $P_i$ for $i\le j$ and leaves it unchanged for $i>j+1$. For $i=j+1$ the new value is at least
$A_j+1-W_j+(c+1)W_j-W_{j+1}=A_{j+1}+1-W_{j+1}$.
These moves preserve value by the recurrence.

On the stable board a coin at position $i$ implies the value through $i$ is at least $A_i+1$. In particular no coin is above $h$. If the digit is positive then
$A_i+1+(a_i-1)W_i\le R\le A_i+a_i W_i$. If zero then $R\le A_i$. This gives the algorithm. Equivalently the digits complement the greedy expansion of $A_{h+1}-n$ within $h+1$ boxes. Indeed the initial complementary value is below $cW_h$, and $W_{i+1}\le(c+1)W_i$ bounds the subsequent greedy digits by $c$. The quotient at $i$ is then $c-a_i$.

Write $s_j$ for the number of initial splits at $j$, starting with zero counts at and above $h$. No split occurs there since the highest occupied box can never decrease. At each $u=h,\ldots,1$, coin balance gives

$$
s_{u-1}=a_u+(c+1)s_u-cs_{u+k+1}.
$$

The extra output of $S_k$ is at zero only. This calculates the lazy length $\sum s_j$ and the paper's first combining count $s_0$.

### Combining counts and length

Scan the stable digits from low to high, appending a spare zero. Use the digits as updated by the scan. For the next maximal run of $\ell$ copies of $c$ starting at $b$, put $d=k+1$ and $q=\lfloor\ell/d\rfloor$.

* If $q=0$, skip it.
* Otherwise record $q$ combines at $b+k$. Add
  $$q(\ell+1)-d q(q+1)/2$$
  to the length and increment the single digit immediately after this run. Resume scanning **at that digit**, which may now be full.

To verify the scan, the first round begins with $C_{b+k}$ followed by successive splits up through the end $t=b+\ell-1$ of the run. Its length is $\ell-d+1$. Its net effect $C_t$ removes the last $d$ full digits and increments the digit following the run. The board is stable again. The remaining initial full segment has length $\ell-d$. While it has at least $d$ digits it is still the first eligible segment. Each new round removes its last $d$ digits and places a single coin in the first of the previously cleared boxes. That coin has a cleared box immediately on its right and newly cleared boxes on its left, since $d\ge2$. All such internal coins stay isolated. The initial remainder has length less than $d$. Only the outgoing first carry can therefore affect later runs. The round lengths sum to the displayed expression. Each round uses no $S_0$, and uses exactly one combine, at $b+k$.

Combining the two scans gives the full combining vector and maximum length in $O(h+1)$ integer arithmetic operations, using prefix sums for the recurrence. This counts operations, with no assumption of constant bit cost.

## Why the order matters

In the Fibonacci case $(c,k)=(1,1)$ start with 15 units. Perform the following 21 splits, listing indices only.

~~~text
0 0 0 0 0 0 0 1 0 1 1 0 1 2 0 1 2 0 3 1 2
~~~

The board is $(2,0,0,1,1)$. Taking $S_0,C_4$ visits the lazy board $(0,1,0,1,1)$ and finishes a policy play. Taking $C_4,S_0$ instead gives the same final board in the same 23 moves. The common prefix cannot have visited the stable lazy board, since it continued splitting. The second ending misses that board too. Thus factorization holds up to a legal reordering and need not describe the original chronological order.
