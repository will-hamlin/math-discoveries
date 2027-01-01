# A one-coin allowance for the opponent

Write $x_i$ for the count of $a_i$, where $a_0=a_1=1$ and $a_{i+1}=i a_i+a_{i-1}$ for $i\ge1$. Only indices $i\ge1$ are actual boxes. From $a_r$ unit coins we play the two-player game of [Bołdyriew et al.](https://arxiv.org/pdf/2009.12475#page=6).

* $C_1$ replaces two units by a 2. For $i\ge2$, $C_i$ consumes $i$ coins at $i$ and one at $i-1$, producing a single coin at $i+1$.
* A split $S_i$ is legal exactly when $i\ge2$ and $x_i\ge i+1$. Our strategy rules out the first split, so we need only its enabling condition.

Call the person following the strategy the defender. On each turn the defender takes the first legal combine in the order $C_3,C_2,C_4,C_5,\ldots$, using $C_1$ last. The other player can choose any legal move.

## The turn invariant

Let $e=0$ when it is the opponent's turn and $e=1$ when it is the defender's turn. Maintain

$$
x_2\le 2+e,\qquad x_i\le i\quad(i\ge3),
$$

and, whenever $C_j$ is legal with $j\ge3$,

$$
K_j:=\sum_{i=2}^{j-1}x_i\le j-2+e.
$$

These hold initially for either seat. The arithmetic lemma below rules out $x_1=0,x_2=3$ under these higher caps for total value $a_r$. Consequently if the defender faces three 2s then $C_2$ is legal. At an opponent node there are no splits. If no combine is legal, neither player has any move. Thus it suffices to verify the invariant after one allowed combine.

### No overflow above the 2s

Suppose $C_i$ is about to overflow an already full box $i+1$, where $i\ge2$. Then $C_{i+1}$ is legal. For $i\ge3$, the inputs of $C_i$ alone give $K_{i+1}\ge i+1$, exceeding the bound $i-1+e$. For $i=2$, the opponent would need two 2s but $K_3\le1$ on that turn. The defender gives $C_3$ priority over $C_2$. Both cases are impossible.

### The 2s

The opponent can add at most one 2. If the defender sees three 2s, $C_2$ is available and either $C_3$ or $C_2$ is played, consuming at least one 2. If there are exactly two 2s, $C_1$ could only increase that count when there are enough units for $C_2$, which has priority. Thus the cap for the next turn holds.

### The lower boxes

Fix $j\ge3$ for which $C_j$ is legal after the move.

If it was already legal, an opponent's move raises $K_j$ by at most one. A defender's move must use a combine $C_i$ with $2\le i\le j$. Taking $C_j$ would empty box $j$, so $i<j$. Such a move reduces $K_j$ by at least one. This is exactly the change in the allowance.

If $C_j$ has just become legal, the new coin is at $j$ or $j-1$.

* A new coin at $j$ came from $C_{j-1}$. For $j\ge4$ that empties box $j-1$, so activation is impossible. For $j=3$ there is at most one 2 left, as required.
* A new coin at $j-1$ came from $C_{j-2}$. Box $j-1$ was empty, since box $j$ did not change. At $j=3$ the new lower count is one. At $j=4$ the move $C_2$ leaves at most one 2 and makes one 5. For $j\ge5$, put $i=j-2$. The old box $i$ was exactly full. $C_i$ clears it, removes one lower coin and adds one at $i+1$. Therefore the new $K_j$ equals the old $K_i$, at most $i-2+e\le j-3$.

This completes the invariant. Each combine decreases the total number of coins. The defender can therefore force completion without a split, from either seat.

## Why the units cannot run out at the wrong time

Suppose $x_1=0,\ x_2=3$, and $x_i\le i$ for $i\ge3$. Put $V_k=\sum_{1\le i<k}a_i x_i$. For $k\ge3$,

$$ 6\le V_k\le a_k+a_{k-1}-1. $$

The base is $V_3=6=5+2-1$. For the step add at most $k a_k$ and use the recurrence.

No $V_k$ can be a sequence term. At $k=3$ this follows from $5<6<17$. Suppose it holds at $k$. When $x_k>0$ we have

$$ a_k<V_{k+1}\le a_{k+1}+a_k-1<a_{k+2}. $$

Equality with $a_{k+1}$ would require $x_k=k$, because at most $k-1$ copies give at most $a_{k+1}-1$. Then $V_k=a_{k-1}$, contrary to induction. When $x_k=0$ there is no change. The finite board's total cannot equal $a_r$, proving the obstruction.

## The winner

Every terminal board has value below $a_j$ in the boxes strictly below $j$. Induct on $j$. For the step, if $x_j<j$ the claim follows from the old bound. If $x_j=j$ with $j\ge2$, then $x_{j-1}=0$ since $C_j$ is unavailable. Use the bound below $j-1$ instead. The base uses $x_1\le1$.

Thus a terminal board of value $a_r$ consists of one coin at $r$. Set $p_0=p_1=0$ and $p_{i+1}=1+i p_i+p_{i-1}$. Each combine increases total price $\sum x_i p_i$ by exactly one. Every split-free play from $a_r$ units therefore has length $p_r$. Reducing the recurrence modulo two gives the repeating list $0,0,1,1,1,0,0,1$ beginning at $r=0$. Both the consecutive price parities and the index parity return to their initial values after eight steps.

Whichever player wants the resulting parity uses the strategy. Player 1 wins for $r\bmod 8\in\{2,3,4,7\}$ and Player 2 wins for the complementary residues.
