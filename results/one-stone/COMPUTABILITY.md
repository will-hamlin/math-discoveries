# No algorithm for all heap sizes

Here is one precise limit on the general classification. The input is a program that computes a single predecessor $f(n)<n$ for every $n>0$. Position 0 is terminal and every positive position has exactly one move, from $n$ to $f(n)$. Use a time bound supplied as part of the program, polynomial in the bit length of $n$. If the program times out or its answer is invalid, take $n-1$. This gives a total effective indexing and avoids any promise about program termination.

**Theorem.** The set of these programs for which every fixed auxiliary heap size gives an ultimately periodic sequence is $\Pi^0_3$-complete under computable many-one reductions. Hardness holds even with ordinary values $n\bmod2$ and with all moves removing either 1 or 3 except at a subset of $\{4\cdot2^q+3:q\ge0\}$.

Here $\Pi^0_3$ means expressible by a universal, then existential, then universal block of natural-number quantifiers over a decidable test. Completeness means that every predicate of that form can be converted into an instance with the same truth value.

## Upper bound

For each $n$ the path to 0 is finite and can be computed, so each selective value $V_k(n)$ can be computed. The required statement is

$$
\forall k\ \exists m,p\ \forall n\quad
p>0\ \land\ \big(n<m\ \lor\ V_k(n+p)=V_k(n)\big).
$$

## Reduction

Start with an arbitrary predicate $\forall r\ \exists y\ \forall z\ R(e,r,y,z)$, with $R$ decidable and $e$ the input. For each $r$ build a computable stream of events which is finite exactly when a suitable $y$ exists.

At stage $t$, discard a candidate $y\le t$ if some $z\le t$ makes the test return false in at most $t$ computation steps. Let $b(r,t)$ be the least surviving $y\le t$, or $t+1$ if there is none. This sequence is nondecreasing. A real witness bounds it, and if there is no witness then every fixed candidate is eventually discarded. For $t\ge1$ record an event when $b(r,t)>b(r,t-1)$.

Use the following simple default predecessor function.

| $n$ | $f(n)$ | Default play length |
|---|---|---|
| $4m$, $m>0$ | $4m-3$ | $2m$ |
| $4m+1$ | $4m$ | $2m+1$ |
| $4m+2$ | $4m+1$ | $2m+2$ |
| $4m+3$ | $4m$ | $2m+1$ |

No vertex ever uses a position of the last type as its predecessor. Thus we can change those positions without affecting the play lengths of any others.

Pair $r,t$ by $q=(r+t)(r+t+1)/2+t$. On an event, replace just the move at $n=4\cdot2^q+3$ by a move to $4r$. This is legal because $r\le q<2^q$, and the new length is $2r+1$. In particular every play length $d(n)$ has parity $n\bmod2$. The program is efficient on binary input. Detecting a special index and inverting the pairing takes polynomial time in the input length. At such an index $q$ is at most that length, so $r,t\le q$. There are at most $(t+1)^2$ bounded simulations per stage. A polynomial time bound for this program can be produced effectively.

## Correctness

If each stream has finitely many events, then for a fixed $k$ only finitely many exceptions have $2r+1<k$. The default lengths tend to infinity. Thus eventually $d(n)\ge k$ and the [binary formula](PROOF.md) gives

$$V_k(n)=2k+((k+n)\bmod2).$$

If some stream $r$ has infinitely many events, put $k=2r+2$. The value dips below $2k$ infinitely often, but beyond a finite prefix every dip belongs to the displayed sparse set. An infinite eventually periodic set has bounded gaps, whereas the gaps between consecutive candidates here tend to infinity. This excludes every period and completes the reduction.

The proof uses only elementary bounded simulation and the formula for forced paths. [Sparse.lean](lean/Sparse.lean) also proves the underlying implication for lengths that become arbitrarily large along every arithmetic progression. The coding of programs and the arithmetical hierarchy argument are on paper.
