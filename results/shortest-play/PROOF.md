# When the lower bound is attained

Use six piles, sorted as $x=(a,b,c,d,e,f)$. Zeros are allowed. Take one counter from one or two different positive piles per turn. Whoever cannot move loses. The winner wants to finish quickly and the loser wants to prolong the game. Write $D$ for the length with both playing optimally, also called **Smith remoteness**. A losing position, or P-position, has even $D$. A winning position has odd $D$.

Put $T=a+b+c+d+e+2f$ and $L=\lfloor T/2\rfloor$. [Sánchez Galán and Xu, Lemma 3.2](https://arxiv.org/pdf/2611.27343#page=3) show $T\le 2D+[D\text{ odd}]$. We give an exact test for $D=L$. It uses at most 21 moves from the original board. There is no recursion in that test.

## The answer

Here are **all** losing positions on the two levels $2D=T$ and $2D=T+1$. Keep the displayed piles in sorted order, including $1\le b$ and $b+1\le d$ on the third line.

| Level | Board | Further conditions |
|---|---|---|
| $2D=T$ | $(0,b,b,d,d,f)$ | $f\ge b+d$ and $b+d+f$ even |
| $2D=T$ | $(1,1,1,1,2,f)$ | $f$ odd |
| $2D=T+1$ | $(1,b,b+1,d,d+1,f)$ | $f\ge b+d+2$ and $b+d+f$ even |
| $2D=T+1$ | $(1,1,1,f,f,f)$ | Every $f\ge1$ |
| $2D=T+1$ | $(1,1,2,2,3,3)$ | This one board |

If $L$ is even, $D=L$ exactly on the first two lines. If $L$ is odd, inspect the legal moves. **A move certifies $D=L$ exactly when it reaches a listed board with length $L-1$.** These are all the remoteness-optimal moves in the winning cases at the bound.

For seven piles the rule changes to taking one from **exactly two** positive piles. Add a seventh pile of size $g\ge f$ to $x$. Its exact-game length is $R(x,g)$. The same test tells whether $R(x,f)=D(x)$, meaning that the very first legal size of the new pile already realizes the full projected length. This follows from the upper bound $R(x,f)\le L$ and the largest-pile reduction recalled in [SHIFTS](SHIFTS.md).

The statement is in [Question](lean/Question.lean). The main equivalences and the optimal move test are [classification and all_moves](lean/Answer.lean). The seven-pile consequence and the all-positive simplification are in [Consequences](lean/Consequences.lean).

## Why two levels suffice

The recurrence selects the least even child length plus one if an even child exists. Otherwise it selects the greatest odd child length plus one, or zero at a terminal position. From a loss of length $D$ all children are winning and have length at most $D-1$. From a win there is a losing child of length $D-1$.

For the lower bound, a win can reduce $T$ by at most three on the way to its optimal losing child. From a loss, if there are at least two positive piles, take one outside a designated maximum. Now $T$ drops by one. Induction using the recurrence gives the bound in both cases. With just one positive pile its size is the length.

When $D=L$ is even, the bound forces $T=2D$. When $D=L$ is odd, an optimal losing child has $T'\ge T-3\ge 2(D-1)-1$ and $T'\le2(D-1)$. This explains the two levels. Conversely, moving to a loss of length $L-1$ wins in at most $L$ turns, and the lower bound prevents an earlier finish under optimal play.

We prove the table by induction on the sum. After each move on tied piles use the leftmost representatives to keep the board sorted. No unequal pair can reverse order after subtracting at most one.

## Equality, necessity

Suppose $x$ loses with $T=2D$. Take any single counter from the first five piles. The resulting length is odd and at most $D-1$. The lower bound on $T-1$ forces that length to be $D-1$. Its optimal reply must reduce $T$ by three, since the reply leaves a loss of length $D-2$. Thus the reply reduces the last pile and one small pile, leaving **another equality case**.

Look only at the five smaller piles immediately after the first move. To get one of the first two rows by reducing one of them, they must have one of these forms.

* A one followed by two equal pairs.
* A zero followed by two pairs, with a gap of one in exactly one of the pairs.
* $(1,1,1,1,3)$ or $(1,1,1,2,2)$.

The sum $M$ of the original five smaller piles is even, $M+2f$ is divisible by four, and $M\le2f$. The last inequality follows by induction because the reply reduces $M$ by two and $f$ by one. The case $M=0$ is immediate.

To see the effect of requiring a repair after **every** possible first choice, write $C=c-b$ and $E=e-d$.

* When $a=0$, decreasing $b$ if positive, or $d$ if $d>c$, forces $C=E=0$. Otherwise $b=0$ and $d=c$. A nonzero row then has $e=2$ and $c$ is 0, 1 or 2.
* When $a=1$, decreasing the first pile gives $C+E=1$. Trying the second pile if it is larger forces $b=1$. Trying the fourth when $d>c$ forces $c=1,d=2,e=3$. With $d=c$, the possibilities are $(1,1,1,1,2)$ and $(1,1,2,2,2)$.
* When $a\ge2$, decreasing the first pile forces $a=2$ and $b=c,d=e$. A jump at $b$ or $d$ permits a move leaving all five at least two. Hence all five are two.

The extra possibilities with all five even have $f$ odd. Lower it to leave six even piles. Two ones and otherwise even piles allow a move on the two ones. All-even positions lose by copying the opponent's selection. The remaining extra row $(1,1,1,2,3)$ has $f$ even. Lower a one and the two, reaching $(0,1,1,1,3,f)$, a loss by the five-pile rule below. This proves necessity. See [ForceCore](lean/ForceCore.lean), [Candidates](lean/Candidates.lean) and [Necessary](lean/Necessary.lean).

## Equality, the replies

For $(0,b,b,d,d,f)$ pair the two copies of each size. Use the following replies, regarding the two members as labeled even if all four sizes coincide.

| Opponent takes from | Reply |
|---|---|
| One paired pile | Its mate and $f$ |
| A paired pile and $f$ | The mate |
| Both members of a pair | $f$ |
| One from each pair | Both mates |
| $f$ alone | Both members of a nonempty pair, or $f$ again if both pairs are empty |

The result is another paired position with the proposed length $b+d+f$ reduced by two. When both pairs are empty, a positive $f$ is even. These replies are legal even at the boundary $f=b+d$.

For $(1,1,1,1,2,f)$ the proposed length is $f+3$. If the opponent takes from two ones, reduce another one and the two to reach $(0,0,0,1,1,f)$. In every other case complete a reduction of one of the ones, the two and $f$ once each, leaving $(0,1,1,1,1,f-1)$. Both destinations are paired with length $f+1$. Thus every opening permits a reply of the required length. The lower bound now proves equality. [Suff](lean/Suff.lean) verifies this strategy.

## One above, necessity

Suppose $x$ loses with $2D=T+1$. With $a=0$ the five-pile rule would require $b,c$ to match in parity and $d,e$ to match in parity. This would make $T$ even. Here and below the rule for $(0,b,c,d,e,f)$ also requires $f\equiv b+d\pmod 2$. It is [Gurvich et al., Theorem 2](https://math.colgate.edu/~integers/ug3/ug3.pdf), reproved in [Five](../seven-piles/lean/Five.lean).

After a single decrement among the first five piles, the child has odd length $D-1$ by the same lower bound. An optimal reply now lowers $T$ by two or three, leading to one of the two levels at length $D-2$.

First suppose the five piles after the opening are all at least two. The reply can reach neither of the first two rows, nor can it produce two ones. The only possibility is the staggered third row with a unique one, obtained by reducing the first pile and $f$. Therefore the board immediately after the opening must have first pile two and both gaps $C,E$ equal to one.

If $a\ge2$, a positive gap $C$ permits reducing $c$ and forces $C=2,E=1$. But then reducing $e$ would require $C=1,E=2$. Thus $C=E=0$, and a jump at $b$ or $d$ is also impossible. All five are equal, hence odd since $T$ is odd. They are at least three. Reducing the first now also fails the test. Consequently **$a=1$**.

Take that one. A reply must lead to the paired first row, since the zero persists. Hence $C,E$ are each at most one. They have the same parity, so they are both zero or both one.

* With two zero gaps, $f>d$ would allow taking the one and $f$ immediately to a five-pile loss. Thus $f=d$. The paired reply has $T'=T-3\le4f$, giving $b=1$. This is the fourth row.
* With two unit gaps the same inequality gives $f\ge b+d$ and parity gives $f\equiv b+d\pmod2$. It remains to resolve $f=b+d$. When $b>1$, decreasing $b$ makes the first gap two and none of the possible replies reaches the required level. Thus $b=1$. When $d>2$, decreasing $d$ similarly forces $d=3$ by the isolated possible reply to $(1,1,2,2,3,3)$. But $(1,1,2,3,4,4)$ can move to the loss $(1,1,1,2,4,4)$. Every opening from the latter allows a reply to one of $(0,0,0,2,4,4)$, $(0,1,1,1,3,4)$ and $(0,1,1,2,2,3)$. The sole remaining boundary case is $d=2$, the fifth row.

The move inequalities are spelled out in [NearCore](lean/NearCore.lean), [First](lean/First.lean) and [NearNeed](lean/NearNeed.lean). In particular the isolated fifth row is essential to the boundary check.

## One above, the replies

We need a short auxiliary bound. For $(0,b,c,d,e,f)$ let $c-b$ and $e-d$ be even with sum at most two, $b+e\le f$ and $b+e+f$ even. The position loses with length at most $c+e+f$. This special case also follows from [Sánchez Galán and Xu, Section 4](https://arxiv.org/pdf/2611.27343#page=5). Here is an independent induction. When both gaps vanish use the paired result. Otherwise one gap is two.

The next tables use indices 1 through 6 in sorted order. A string like 236 means that across the two turns together piles 2, 3 and 6 are each reduced once. Repeated digits mean two reductions on that pile, one per turn. Subtract the opening digits to find the reply. Only legal openings need be considered.

| Opening in the auxiliary position | Combined reductions |
|---|---|
| 2, 23, 26 | 236 |
| 3 | 33 |
| 4, 45, 46 | 456 |
| 5 | 55 |
| 6 | 236 if $b>0$, otherwise 66 |
| 24, 25 | 2345 |
| 34 | 3344 |
| 36 | 236 if $b>0$, otherwise 3366 |
| 56 | 5566 |

Each destination satisfies the auxiliary conditions with $c+e+f$ reduced by at least two. [WideMoves](lean/WideMoves.lean) checks legality and the length bound.

For the staggered third row use this list.

| Opening | Combined reductions |
|---|---|
| 1, 3, 5, 13, 15, 35 | 135 |
| 12, 16, 25, 56 | 1256 |
| 14, 34, 36, 46 | 1346 |
| 2, 23, 26 | 236 |
| 4, 45 | 456 |
| 24 | 2345 |
| 6 | 236 if $b>1$, otherwise 456 if $d>b+1$, otherwise 66 |

The first three groups end in an auxiliary position. The others end in another staggered position or the fifth row. Each gives an even length at most two less than the proposed one. [Steps](lean/Steps.lean) verifies the cases including ties.

For $(1,1,1,f,f,f)$, if only ones are selected among the first three, complete 123. Otherwise complete 145. For $(1,1,2,2,3,3)$ use 1256 after 12 or 56, use 345 after 34 and use 135 after every other legal opening. These are [TwoShort](lean/TwoShort.lean).

Thus every opening admits a winning reply reaching a loss within the claimed length. The lower bound and even parity force equality. This completes the [two-level proof](lean/Answer.lean).
