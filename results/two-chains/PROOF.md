# The same shortest period in every game

## Claim

There is a family of two-chain poset games indexed by program codes $e$. The finite part $A$ is always a separate chain of size three. Let $L_e(m,n)$ mean that the player to move loses at $A_{m,n}$ under normal play. Then

1. order comparisons are primitive recursive jointly in the code and the two points,
2. for each $m$ there is exactly one $n=f_e(m)$ with $L_e(m,n)$, and $f_e(m)$ is primitive recursive jointly in $(e,m)$,
3. the positive eventual periods of $f_e(m)-m$ are exactly the multiples of four,
4. no total computable function of $e$ gives a valid starting index for an eventual period, even if allowed to overshoot the least start by any amount.

Even the set of codes for which period four works from zero is not recursively enumerable. All the negative results hold on the promised family. There is no need to test arbitrary inputs for legality or termination.

## 1. Two chains and one possible comparison

Use increasing chains $C=(c_1,c_2,\ldots)$ and $D=(d_1,d_2,\ldots)$. A move removes a point and everything above it. The initial position with parameters $m,n$ deletes the upward cones of $c_{m+1}$ and $d_{n+1}$, as in [Byrnes, §2](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=4). There are two possibilities.

* **Separate.** No cross comparisons.
* **Cut at $M$.** For a positive multiple $M$ of four, impose $d_{M+1}<c_{M+1}$ and take the transitive closure.

In the second case, if $n\le M$ then only $\min(m,M)$ points on $C$ survive. Otherwise all $m$ do. There are always exactly $n$ points on $D$. In particular different $n$ give different boards. We first ignore the separate pile $A$.

A move on $D$ changes the parameters to $(m,j)$ for any $j<n$. A move on $C$ changes them to $(i,n)$ for $i<m$, except that $i\ge M$ is forbidden when $n\le M$. These moves already include any automatic trimming. Different parameter pairs can name the same physical position.

## 2. Compute the first four values

The Grundy value $g$ is the least nonnegative integer absent among the values of the options. In particular a move to one's own value is impossible, and every smaller value is available. Write $\oplus$ for binary xor.

**Two independent piles of lengths $x,y$ have value $x\oplus y$.** Changing one length changes the xor. For any $z<x\oplus y$, look at the highest bit where $z$ and $x\oplus y$ differ. Exactly one length has a one there. If it is $x$, change $x$ to $z\oplus y$, which agrees above that bit and is smaller there. The other case interchanges the piles. This proves the assertion by the least-missing-value rule.

With no cut, the unique column with value $k$ is therefore $n=m\oplus k$. With a cut this still holds whenever $m<M$. For $m\ge M$ we claim that the four columns for $k=0,1,2,3$ are

$$
M,\qquad m+1,\qquad 1+(m\oplus 1),\qquad 1+(m\oplus 2).
$$

Here is a short derivation that also explains the change of pattern.

* When $n\le M$ the board consists of two independent piles of lengths $M,n$. Their xor is zero at $n=M$ and at least four for $n<M$, since $4\mid M$.
* When $n>M$, put $x=m-M$ and $y=n-M-1$. Moves that stay in this region are exactly the independent reductions of $x$ or $y$. Moving to $n=M$ always supplies value zero. Other exits have value at least four. Indeed, a move to $i<M$ leaves independent piles of sizes $i,n$ on opposite sides of a multiple of four, and we already treated $n<M$.
* Hence for $k=1,2,3$ in the region, $g=k$ exactly when $x\oplus y=k-1$. For precision, induct on $x+y$. When the xor is $0,1$ or $2$, the internal moves supply all lower shifted values and omit the required one. When the xor is at least three, they supply all three. The exits supply zero and cannot interfere with values one through three.

Solving for $n$ gives the displayed columns because xor with $0,1,2$ changes only the low two bits and $4\mid M$. This proof only needs the first four values. The [Lean proof](lean/Four.lean) obtains them independently by checking the legal moves for each proposed column.

## 3. Add the pile of three

For any finite position of value $g$, adjoining an independent pile of $a$ counters gives a losing position exactly when $g=a$. A move from equality breaks it. From inequality the player can reduce the larger side to the smaller one, using the definition of $g$ when it is the larger side. Induction on the number of counters and points justifies the strategy. [Play.lean](lean/Play.lean) proves this from the recursive win/loss rule.

Apply it with $a=3$. The following table gives $f_e(m)-m$, the difference between the required length of the third pile and the index of the second.

| Situation | $m\bmod 4=0$ | $1$ | $2$ | $3$ |
|---|---:|---:|---:|---:|
| No cut, or $m<M$ | 3 | 1 | −1 | −3 |
| Cut, $m\ge M$ | 3 | 3 | −1 | −1 |

Each row has least period four. A shift preserving its infinite repetition must be zero modulo four, by inspection of the four cyclic shifts. In the cut case $m=M-1$ has difference $-3$ and every later entry is different from $-3$. Thus **no positive shift at all** works from any $b<M$. The exact start is $M$, or zero with no cut.

There is one losing answer per $m$, so saying that $p$ works from $b$ is equivalent to

$$
\forall m\ge b,\ \forall n,\qquad L_e(m,n)\iff L_e(m+p,n+p).
$$

The $n$ coordinates are unbounded, hence there are infinitely many distinct losing boards in either case.

## 4. A bounded comparison program

Let $H(e,s)$ mean that evaluating program $e$ on zero has succeeded by stage $s$. Use the bounded evaluator from [mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/PartrecCode.lean). This predicate is primitive recursive, monotone in $s$, false at zero, and eventually true exactly for halting programs. A stage refers to the evaluator's fuel, which need not count machine instructions.

Use zero-based subscripts **in the program**. For $i,j\ge0$, answer the comparison query by

$$
d_{j+1}<c_{i+1}
\iff
H(e,\lfloor i/4\rfloor)
\ \land\
\neg H(e,\lfloor\max(j-1,0)/4\rfloor).
$$

There are no comparisons in the opposite direction. If $e$ never halts, we get separate chains. If the first successful stage is $t$, this condition is exactly $i\ge4t$ and $j\le4t$. That is the single cut at $M=4t$. The code for the comparison performs only bounded evaluations and never needs to find $t$.

Even $f_e(m)$ itself needs just one bounded test. Use the second row of the table if $H(e,\lfloor m/4\rfloor)$ holds and the first otherwise. This is the [primitive recursive pointwise formula](lean/Output.lean).

## 5. Why even an upper bound is impossible

Suppose a computable $B(e)$ always bounds a valid starting index. Since any later index works too, take $B(e)$ itself. Whenever the program halts, its first successful stage satisfies $4t\le B(e)$. Thus evaluating $H(e,B(e))$ would decide halting, a contradiction. This also rules out a solver given the actual least period four in advance. A program that reads comparison code rather than an index $e$ would suffice as well, since one can insert the numeral $e$ into the fixed comparison program.

Period four works from zero exactly in the nonhalting case. A procedure that eventually accepted all and only correct claims of this form would semidecide nonhalting. Running it alongside ordinary simulation would decide halting. In particular the test of a proposed infinite pattern cannot in general be replaced by searching for a finite certificate of its correctness.

The answers above are uniform statements about the **input presentation**. [The constructive case](FORMULAS.md) describes what changes when the comparisons are given by formulas in a decidable theory.

## Two consequences without the third pile

For the same two chains alone, the column of value one swaps neighbors before the cut and is $m+1$ from the cut onward. Its least eventual period is two without a cut and one with it. Consequently even deciding whether period one suffices is impossible. Period two is always valid eventually and again has no computable bound on its start.

The column of value zero is $m$ without a cut and $\min(m,M)$ with one. In the latter case all pairs $(m,M)$ with $m\ge M$ name the same board. It is therefore also undecidable whether infinitely many **distinct** boards have value zero. See [Onset.lean](lean/Onset.lean) and [Uniform.lean](lean/Uniform.lean).
