# Optimal lengths for variable two-term recurrences

Use the paper's indexing, starting at **one**. Lean and Python subtract one from every index. Fix any positive integers $b_i$ and put

$$ a_0=a_1=1,\quad a_{i+1}=b_i a_i+a_{i-1}\qquad(i\ge1). $$

The box for $a_0$ is identified with box 1. In the original game $b_i=i$.

* A combine $C_i$ consumes $b_i$ coins at $i$ and one at $\max(1,i-1)$. It produces one at $i+1$.
* For $i\ge2$ a split $S_i$ consumes $b_i+1$ at $i$ and produces one at $i+1$, $b_{i-1}-1$ at $i-1$ and one at $\max(1,i-2)$.
* Write $S_1=C_1$ for a single move. Include it among the splits when choosing a longest play and among the combines when counting the shortest. Other splits are **proper**.

Thus as changes to the count vector, with $C_0=0$,

$$ S_i=C_i-C_{i-1}. \tag{1} $$

This follows by subtracting the input and output vectors. Both kinds of moves preserve total value.

## 1. Termination and terminal forms

For a finite board $x$ give its coins weights

$$ w_0=w_1=4,\qquad w_{i+1}=b_i w_i+w_{i-1}-i. $$

We have $w_i\ge i+2$ by induction, using $b_i\ge1$. A combine decreases the total weight by $i$ and (1) gives a decrease of one for every split. Hence every play terminates, even for coefficients that drop so abruptly that a split increases the number of coins. From $N$ units there are at most $4N$ moves.

A board is **stable** when $x_i\le b_i$ everywhere. It is terminal precisely when stable and $x_i=b_i$ implies $x_{i-1}=0$ for $i\ge2$. Its prefix through $i$ has value strictly less than $a_{i+1}$. This follows by induction. If $x_i<b_i$, the prefix below it is worth less than $a_i$. If $x_i=b_i$ and $i\ge2$, the prefix below it is worth less than $a_{i-1}$. For $i=1$ use $a_2=b_1+1$. Thus the terminal form is the greedy expansion and is unique.

## 2. The exact maximum

**Policy.** Whenever a split is available take any split. Otherwise take the legal combine with least index. Stop when no move remains.

**Claim.** On every finite nonnegative board this gives a longest play. All longest plays have identical multisets of labeled moves. They can be reordered legally to begin with any prescribed complete split phase, which itself always has the same multiset and stable endpoint.

Here are the two exchanges proving the claim. Moves with disjoint input supports that are enabled together can be taken in either order. The outputs may hit the other move's inputs, because that move was already enabled.

### An eligible split can be moved first

Suppose $S_j$ is enabled. A longest play cannot begin with a combine $C_i$, $i\ge2$, using box $j$. The only possibilities are $j=i$ and $j=i-1$. Replace $C_i$ by

$$ S_j,S_{j+1},\ldots,S_i,C_{j-1} $$

and omit $C_0$. The first split is available, and if a second is needed, it is enabled by the new coin arriving at the already full box $i$. To see that the final combine is available when $j>1$, equation (1) says the board just before it is the original result of $C_i$ with one coin removed at $j$ and the inputs of $C_{j-1}$ restored. The result of $C_i$ has at least one coin at $j$, since $S_j$ was enabled. This is a legal replacement with the same result and greater length, a contradiction.

Thus a different first move in a longest play has disjoint input from $S_j$. The split stays enabled. Induction on the remaining length brings it next, and commuting brings it first. The same induction with only splits proves uniqueness of the complete split phase up to permutation, since distinct splits have disjoint inputs and cannot make one another unavailable.

### The least legal combine can be moved first on a stable board

Let its index be $i$. If a longest play starts at $j>i$, then $j\ne i+1$. Otherwise $C_i,S_{i+1}$ replaces $C_{i+1}$ and gains a turn.

Thus $j\ge i+2$. Let $t$ be the end of the consecutive full boxes starting at $j$. By the split exchange the play can be rearranged to begin with $C_j,S_{j+1},\ldots,S_t$. By (1) this has the net effect of $C_t$. The board is again stable and unchanged through box $i$, so $i$ is still least. Induction on the shorter remaining play brings $C_i$ next. Its inputs are disjoint from the entire prefix and it was enabled originally, so it can pass the prefix.

At every step either exchange brings the policy's requested move to the front of **any** longest play without changing its multiset. Iterate on the suffix to prove the claim.

## 3. Minimum and every length between

Put $p_0=p_1=0$ and $p_{i+1}=b_i p_i+p_{i-1}+1$. A combine adds one to the total price and a proper split adds zero by (1). The number of combines is therefore invariant among complete plays. From units, with terminal digits $g_i$, it is $\sum_i g_i p_i$.

The policy of choosing the highest input index always realizes this minimum from units. No proper split is available initially. When no proper split is available, an enabled $C_i$ with a full box at $i+1$ also enables $C_{i+1}$ on the original board. So the highest move is a combine that cannot overfill its output. This preserves the condition and proves the minimum.

Any complete play from units containing a proper split can be shortened by one. Move its first proper split $S_j$ back past prior combines until the first one encountered that produces at $j$. If a combine did not produce at $j$, the split was already enabled before it. Even when the combine consumed some inputs at $j$, the original count sufficed for both consumptions, so their order can be reversed. A producing combine must be encountered as the initial board has no proper split. Replace $C_{j-1}, S_j$ by $C_j$, which is enabled since $j$ already contained at least $b_j$ coins and $j-1$ had a coin. Repeat until no proper split remains. This proves the interval assertion.

The same proof holds for any finite start with no proper split available. For arbitrary starts the set of lengths can have holes. In fact the distance between consecutive attainable lengths is always at most two. Induct on the termination bound and group plays by their first move. Each group satisfies the bound by induction. Any two groups have a pair of lengths within two of one another. Disjoint inputs give a common two-step result. Two overlapping combines are adjacent and give a one-step versus two-step replacement by (1). The split versus combine replacement in §2 uses at most three steps versus one. Completing from the common result proves the assertion. A gap larger than two would separate two groups, which is impossible. For $b_i=i$, a start with three 2s and three 5s allows precisely one or three turns.

## 4. Computing both endpoints in a linear number of digit operations

For $N>0$ write $A_i=\sum_{u<i}b_u a_u$ with indices starting at 1. Take the least $h$ with $N\le A_{h+1}$. Starting at $R=N$, visit $i=h,h-1,\ldots,1$ and set

$$
\lambda_i=\max\left(0,\left\lceil\frac{R-A_i}{a_i}\right\rceil\right),
\qquad R\gets R-\lambda_i a_i .
$$

These are the stable digits of the initial split phase. Indeed for each $i$ throughout that phase, a coin at or above $i$ implies the prefix value $P_i$ strictly below $i$ is at least $A_i+1-a_i$. Initially this holds. A split at $j$ can only increase or preserve $P_i$ when $i\le j$, and preserves it when $i>j+1$. For $i=j+1$ its new value is at least

$$ A_j+1-a_j+(b_j+1)a_j-a_{j+1}=A_{j+1}+1-a_{j+1}. $$

In particular a positive digit at $i$ in the stable result implies the value through $i$ exceeds $A_i$, so there is none above $h$. The prefix below a positive digit lies between $A_i+1-a_i$ and $A_i$ inclusive. A zero digit leaves at most $A_i$ through that position. This proves the digit calculation.

The split phase takes $4N-\sum_i\lambda_i w_i$ moves. On the resulting stable digits scan upwards from box 2, using the current digits, and append a spare zero. Find the first legal combine $C_i$, and let $t$ be the end of its run of full boxes. One round is $C_i,S_{i+1},\ldots,S_t$, contributing $t-i+1$ turns with the net effect of $C_t$. Perform the following batch.

* Take $q=1+\lfloor(t-i)/2\rfloor$ rounds. Add $q(t-i+2-q)$ to the length.
* Update the board by the net combines at $t,t-2,\ldots,t-2(q-1)$ in that order. Count $q$ actual combines at $i$.
* Resume the search at $t+1$.

After the first round, $t$ is empty and $t-1$ has lost one coin. If $t-2\ge i$ the next full segment thus ends at $t-2$, with the same first eligible index. Each later carry into a previously reduced box is blocked from combining by the empty box directly below it. When the batch ends no combine through $t$ remains possible. At the bottom of the batch either $i$ was cleared, or $i$ lost one coin with $i+1$ cleared. Lower boxes can only have lost coins. This proves the scan and its sum of round lengths. Even an outgoing carry into an extra box cannot activate that box as it sits over the empty $t$.

The resulting board gives $g$, so the lower endpoint follows by §3 too. Each position is scanned and updated a bounded number of times. This is $O(r)$ integer arithmetic operations when $a_r\le N<a_{r+1}$, since $A_{r+1}=a_{r+1}+a_r-2\ge N$ and hence $h\le r$. The operation count assumes random access to $b_i$ and makes no claim of constant bit cost. For $N=0$ both lengths are zero.

## 5. Sharp bounds for the published game

Take $b_i=i$. A split reduces the coin count by one. A combine $C_i$ reduces it by $i$. Thus if $q_i$ counts actual combines at $i\ge2$ in the scan, the upper endpoint is exactly

$$ L(N)=N-\sum_i g_i-\sum_{i\ge2}(i-1)q_i. $$

The paper already gives the upper bound $N-\sum_i g_i$. This formula computes its exact loss. The deficit from $N$ itself has the sharp bound

$$ 0\le N-L(N)\le 1+\binom r2\qquad(0\le N<a_{r+1},\ r\ge1). $$

To prove it, pad the stable digits $\lambda$ to length $r$. The first phase takes $N-\sum\lambda_i$ turns. Compare $\lambda$ with $m_1=1$, $m_i=i-1$ for $i\ge2$. Each surplus is exactly one, at a full box $i\ge2$. If its predecessor is zero, charge this surplus to that distinct predecessor's deficit, which is at least one. Otherwise $C_i$ is enabled initially on the stable board.

Every such initially enabled index accounts for at least one subsequent turn. Indeed the first round in a batch acts once at every index from its first legal combine through the end of the run. The box immediately after the run was not full before that round. No original activation above it is lost, since that box only gains a coin and higher boxes do not change. Induct on the remaining scan. This pays for all the other surpluses, proving the bound.

It is attained at $N_r=1+\sum_{i=2}^r(i-1)a_i$, the [same integer](../combine-constant/PROOF.md) maximizing the shortest-game discrepancy. Its digits $m_i$ are terminal and also the split-phase digits. In fact at every position $i$ the unused lower capacity is $\sum_{2\le u<i}a_u<a_i$ by the prefix bound for the legal digits $0,1,1,\ldots$. The ceiling formula therefore returns $m_i$. This also proves sharpness within $[a_r,a_{r+1})$. In particular $L(N)/N\to1$ since $a_r\ge(r-1)!$.

## Verification boundary

Lean verifies the arbitrary-coefficient game, termination, optimal exchanges, uniqueness statements, unit-start length interval and the exact coin identity for $b_i=i$. The batch algorithm, sharp deficit, and distance-two bound for unrestricted starting boards are written proofs. The independent program checks the algorithm against exhaustive move trees and enumerates the deficit on complete small intervals.
