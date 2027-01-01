# Acting on the largest available input is optimal

## Rules

Use the [generalized game](https://arxiv.org/pdf/1809.04883#page=4) with $c,k\ge1$, and number boxes from zero. Set $W_0=1$. The combine $C_i$ takes $c$ coins at each box from $\max(0,i-k)$ through $i$, plus one more at zero if $i<k$, and makes one coin at $i+1$. This defines the denomination $W_{i+1}$ as the value consumed.

The split $S_i$ takes $c+1$ coins at $i$ and makes a coin at $i+1$. It also returns one coin at zero when $i=k$, or $c$ at $i-k-1$ when $i>k$. Count $S_0=C_0$ once, as a **combine**. A **proper split** means $S_i$ for $i>0$. As change vectors we have

$$ S_i=C_i-C_{i-1}\quad(i>0). $$

The [termination argument](../zeckendorf/PROOF.md#termination) applies on every finite board. All moves preserve denomination value.

## Counting the unavoidable moves

Assign a second price $p_i$ to each denomination.

$$
p_0=0,\qquad
p_{i+1}=1+c\sum_{j=\max(0,i-k)}^i p_j .
$$

A combine increases total price by exactly one. The extra unit at the low boundary costs zero. By the difference identity, a proper split preserves price.

Every terminal board has digits at most $c$ and no $k+1$ consecutive digits equal to $c$. Its value below box $i$ is strictly less than $W_i$. Here is an induction proof. For $i=0$ the claim is immediate. Compare the digits below $i+1$ to the input vector of $C_i$. There is a deficit in some required box $u$, since that combine is illegal. In the higher boxes through $i$ the counts are at most the required $c$. By induction the entire value below $u$ is smaller than the single missing coin at $u$. This proves the claim for $i+1$.

Consequently terminal digits are recovered from the total value by ordinary greedy division from the top. In particular they depend only on the starting value. Write them as $g_i$. From $n$ units every complete play has exactly

$$ M(n)=\sum_i p_i g_i $$

combines. A game with $s$ proper splits therefore has length $M(n)+s$.

## The largest-input policy

Suppose each positive-index count is at most $c$, as initially. The only available moves are combines. Choose the largest $i$ at which $C_i$ is legal. Its output box cannot already contain $c$ coins. Otherwise $C_{i+1}$ is legal, since all of its other input requirements are contained in those of $C_i$. This holds for truncated windows as well.

Thus all positive-index counts stay at most $c$. The policy is forced at every step and never makes a proper split. It attains $M(n)$, which proves Conjecture 3.5 at $c=1,k=2$. More generally the proof works from any board with at most $c$ coins in each positive box, subtracting its initial price from the final price.

## No gaps from unit starts

Take a game containing a proper split. Let $S_j$ be its first one. All preceding moves are combines. There was an earlier $C_{j-1}$, since box $j$ started with at most $c$ coins and now contains at least $c+1$.

Bring $S_j$ backwards until it is immediately after the last such $C_{j-1}$. Each crossed combine had no output at $j$. Even after its inputs were taken there were at least $c+1$ coins there. So, doing the split first leaves every required input available. The order change preserves the common destination.

Contract $C_{j-1},S_j$ to $C_j$. Before that pair there were at least $c$ coins at $j$, and all other inputs of $C_j$ were available for $C_{j-1}$. The pair and the single move have the same change vector. This removes exactly one turn and leaves the suffix legal. Starting with a longest game and repeating proves the interval statement.

### Gaps on other boards

Take $x_0=0$, $x_1=c+1$, $x_2=\cdots=x_{k+1}=c$, and zero elsewhere. Initially only $C_{k+1}$ and $S_1$ are available. The combine ends the game with one coin at each of $1,k+2$.

After $S_1$, the only continuation is $S_2,\ldots,S_{k+1},C_0$. Each successive split clears its input and raises the next full digit by one. The root stays empty until $S_k$, which returns one coin. $S_{k+1}$ returns the other $c$ coins. Before that last return the cleared box at 1 prevents a full window, and the truncated combines lack enough units. The last $C_0$ reaches the same terminal board. Hence the attainable lengths are exactly $\{1,k+2\}$.

## Size of the minimum

Put $d=k+1$ and let $\rho$ be the unique root in $(0,1)$ of $D(z)=1-c(z+\cdots+z^d)$. There is a bounded-error formula, with constants depending only on $c,k$.

$$
M(n)=\frac{\rho}{1-\rho^d}n-\frac{\sum_i g_i}{cd-1}+O(1).
$$

Indeed the generating functions for the two prices are

$$
W(z)=\frac{1+z+\cdots+z^{d-1}}{D(z)},\qquad
P(z)=\frac{z}{(1-z)D(z)}.
$$

All roots of $D$ except $\rho$ have modulus greater than one. For radii $r<1$ sufficiently close to one, $(c+1)r>1+cr^{d+1}$ because $cd>1$. Apply Rouché's theorem on that circle to $(1-z)D(z)=1-(c+1)z+cz^{d+1}$. On the unit circle equality of the moduli in $1+cz^{d+1}=(c+1)z$ forces $z=1$, which is not a root of $D$.

Subtract $\rho W(z)/(1-\rho^d)$ from $P(z)$ to cancel the simple pole at $\rho$. The remaining pole at one contributes $1/(1-cd)$ to every coefficient. After removing it, the coefficients decay exponentially. Summing against digits bounded by $c$ gives the displayed estimate. For $(1,2)$ the leading constant is approximately $0.6477989$.
