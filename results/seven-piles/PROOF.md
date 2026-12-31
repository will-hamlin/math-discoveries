# Why moving six counters reverses the winner

All piles are nonnegative integers in increasing order, with ties allowed. A **loss** is a position from which the player about to move loses against perfect play. The player unable to move loses. We use two rules.

* In the seven-pile game choose **two** different positive piles and subtract one from each.
* In the six-pile game choose **one or two** different positive piles and subtract one from each. This is Moore's slow 2-Nim.

When the seventh pile $g$ is at least the sum of the other six, removing it gives the six-pile game. A single decrement below it uses $g$ as partner. A double decrement leaves $g$ alone. Either way $g$ still dominates the sum after the move, and both games end together. This is the elementary large-pile case of [Sánchez Galán and Xu, Theorem 3.1](https://arxiv.org/pdf/2611.27343#page=3). We prove the reduction directly in [Project](lean/Project.lean).

## A sharp bound in the six-pile game

Write the board as $(a,b,c,d,e,f)$ and put $M=a+b+c+d+e$. Suppose $f\ge M-3$. **Adding two counters to $f$ preserves the winner.** The constant 3 is best possible. Six ones lose, since removing one or two ones is the ordinary subtraction game with moves 1 and 2. Changing the last one to a three wins, by taking from the three and a one and leaving $(0,1,1,1,1,2)$. The latter is a loss by the table below. The first position has $M-f=4$. [Gurvich, Heubach, Ho and Chikin, p. 10](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=10) already give the winning position with a three.

Here is the more precise result. Put $C=c-b$, $D=d-c$, $E=e-d$. Use the first applicable row.

| Condition | When is it a loss? |
|---|---|
| $a,C,E$ all even | $f$ and $D$ have the same parity. Equivalently $f$ and $b+d$ have the same parity. |
| $a=b=c=d$ odd and $e$ even | $f$ is odd. |
| $a,C,E$ all odd | $f$ and $D$ have the same parity if the reference position loses, and opposite parity if it wins. |
| All other cases | Never. |

The reference position for the third row is

$$
(a,a,a+C,a+C,a+C+E,5a+3C+E-3).
$$

Its last pile is even and at least as large as the preceding one. This row needs one outcome for each triple $(a,C,E)$. It gives a period theorem even when the reference position is the original position itself. We have no closed formula here for that one bit. When $M$ is even, the third row is impossible since $M$ has the parity of $a+C+E$. **The other three rows give a direct test with no game search.** See [Large](lean/Large.lean) and [Challenge](lean/Challenge.lean).

## What this says about the puzzle

Take $(a,a,a,d,e,f,g)$ with $a,d,f$ odd, $e$ even, $3a+d+e\le f+2$ and $g\ge 3a+d+e+f$. The first five piles have even sum. The table says the board loses exactly when $a=d$. This alone needs only $3a+d+e\le f+3$.

Suppose $a<d$. The extra unit of slack ensures that every opening still satisfies the large-pile bound. Since $d-a\ge2$, the fourth pile stays above the first. If the smallest pile is still odd, the first three piles are unchanged and no losing row applies. If it is even, the first row requires the second and third piles to have equal parity. Exactly one of the three copies of $a$ must have been touched. Now the fourth and fifth piles must match in parity. Taking from $e$ makes them both odd, but $b+d$ would then be even, disagreeing with the still odd $f$. Taking from $d$ works. Thus the three physical choices all give the same sorted board

$$
(a-1,a,a,d-1,e,f,g).
$$

Set $e=10$, take any odd $f\ge21$ and any $g\ge f+22$. Both $(3,3,3,3)$ and $(1,1,1,9)$ sum to 12. The former loses. With the latter take from the nine and any one. [Challenge](lean/Challenge.lean) proves the complete list of winning replies to the problem, including the unbounded parameters.

## Proof of the table

Treat the first five piles as a row, keeping $f$ separate. Use the five gaps $(a,B,C,D,E)$ with $B=b-a$. The sum of the first five piles is $5a+4B+3C+2D+E$. For each row label the proposed losing values of $f$ by one of five codes.

* Code 0 means there are no losing values in range.
* Codes 1 and 2 mean even and odd respectively.
* Codes 3 and 4 use the outcome of the same reference position, with $D$ even and odd respectively.

Call 1 and 2 opposite, and 3 and 4 opposite when the reference positions agree. The following finite observations concern moves on the first five piles only.

1. From code 0 there is a single decrement reaching a nonzero code, or there are two double decrements reaching codes 1 and 2.
2. From any other code, each single decrement leads to code 0. Each double decrement leads to code 0 or the opposite code. In the reference case an opposite move reduces either piles 2 and 3 or piles 4 and 5 together, so $a,C,E$ stay fixed.
3. If a nonzero code has no opposite double decrement, either the five piles are all even, or the row is a reference row with $B=D=0$.

For completeness, let $m_i$ be 1 at selected indices and 0 elsewhere, with $m_0=0$. Gap $i$ changes by $m_{i-1}-m_i$. Legality requires nonnegative new gaps. This picks the leftmost representatives among tied piles and covers every sorted successor. For each gap, retain 0 and 1, and replace larger values by 2 or 3 of the same parity. Legality, zero tests and parity tests before and after every move are unchanged. Thus there are just $4^5=1,024$ checks. [Fold](lean/Fold.lean) proves this reduction, [Box](lean/Box.lean) checks the finite list in the kernel, and [Phases](lean/Phases.lean) extracts the three observations. An [independent Python check](verify.py) uses actual pile sizes and sorts after moving.

Induct on $M$. If $a=0$, we are in the known five-pile game of [Gurvich et al., Theorem 2](https://math.colgate.edu/~integers/ug3/ug3.pdf). For the five remaining piles the losing condition is that $c-b$ and $e-d$ are even and $b$ has the parity of $f-e$. It agrees with the table. [Five](lean/Five.lean) proves the base case independently by preserving zero and parity on five gaps and checking $3^5$ possibilities.

Now $a>0$ implies $f\ge M-3\ge e+1$. The last pile is separate. Any move using one or two of the first five piles decreases $M$ by at least as much as it decreases $f$, so induction applies to all such moves.

* For code 0, use observation 1. With a single decrement, include $f$ as partner or leave it alone, choosing the losing parity at the child. With two double-decrement choices one reaches the required parity. Thus there is always a winning move.
* For a nonzero code with an opposite double decrement, the wrong parity can move to a loss by that pair. At the proposed losing parity every move using the first five piles leads to a win by observation 2. A move using only $f$ also leads to a win, since one can then use the opposite pair. This last response is valid even at $f=M-3$ since the pair decreases $M$ by two.
* When all five piles are even, the proposed losing values of $f$ are even. With six even piles copy the opponent's move on exactly the same piles. This restores evenness and the game is finite. From odd $f$ take one from it.
* In the remaining reference row start at $f=M-3$. There the rule holds by definition. Each higher value alternates. If the preceding value lost, moving to it wins. If it won, the proposed value now loses since the other moves are excluded by observation 2.

This proves all rows and period two throughout the claimed range. [Truth](lean/Truth.lean) implements the induction.

## Exactly which additions work in the even-subtotal range?

Add a fixed sorted vector $y$ of six nonnegative integers in order. Require the winner to agree for every board with **even input $M$** for which both boards satisfy the bound. There is no assumption on the output parity. Then precisely the following additions work.

$$
y=(2r,2r,2r,2r,2u,2v),\qquad 0\le r\le u\le v.
$$

Sufficiency follows directly from the table. To prove necessity, choose a large even $F$, for example $10+2\sum y_i$. Both $(0,0,0,2,2,F)$ and $(1,1,1,1,2,F+1)$ lose. After translation the first cannot meet the four-way tie condition. Therefore its first pile and its gap $C$ have the same parity. In the second translated board the first parity switches while $C$ stays fixed. Only the four-way tie can work. That tie forces the first four increments to coincide, and the prescribed parities force all six increments even. This is [Classify](lean/Classify.lean).

## Restrictions without size or subtotal conditions

Any global seven-pile shift projects to a global six-pile Moore shift by choosing $g$ large enough for both boards. Thus its first six coordinates have the form above. Also $v\le4r+u$. Indeed, applying the shift to six ones would put that losing position in range if $v>4r+u$, and none of the losing rows would apply.

For the case $r=0$, the following small table is useful on its own. With only zeros and ones in the first four piles, the number of ones there determines the rule for the final two.

| Ones | Losing condition on $e,f$ |
|---|---|
| 0 | Both even |
| 1 | Both odd |
| 2 | Never |
| 3 | $e$ odd and $f$ even |
| 4 | $e$ even and $f$ odd, or $e=f=1$ |

[Binary](lean/Binary.lean) proves that no move joins two listed positions, and every unlisted position can move to one. Since a shift with $r=0$ must keep the six ones losing, the last two increments must also be zero. Finally $(0,0,0,0,1,2,2)$ loses under the seven-pile rule, while any increase to its last pile gives a win by projection. This excludes a shift on the seventh coordinate alone. See [Suffix](lean/Suffix.lean) and [Parity](lean/Parity.lean).

These are necessary conditions on a global shift. The proofs here do not decide whether any nonzero one exists, or give all seven-pile remotenesses.
