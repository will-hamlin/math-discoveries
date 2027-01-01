# The winner for every number of units

Consider the two-player [nonconstant game of Bołdyriew et al.](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=6), under normal play. The last move wins. Write $a_0=a_1=1$ and $a_{i+1}=i a_i+a_{i-1}$. The unit box has index 1. Let $x_i$ count the coins at index $i$.

* $C_1$ joins two units to make one 2. For $i\ge2$, $C_i$ joins $i$ coins at $i$ and one at $i-1$ to make one at $i+1$.
* For $i\ge2$, $S_i$ uses $i+1$ coins at $i$. Its change vector is $C_i-C_{i-1}$. It produces one coin at $i+1$, $i-2$ at $i-1$ and one at $\max(1,i-2)$.

All moves strictly decrease the number of coins and preserve value. The terminal form $g$ is the greedy expansion. Indeed $g_i\le i$ and a full digit at $i\ge2$ forces a zero immediately below it. By induction the value of the prefix through $i$ is less than $a_{i+1}$, which proves uniqueness. Now set

$$ p_0=p_1=0,\quad p_{i+1}=i p_i+p_{i-1}+1,\qquad M=\sum_i g_i p_i. $$

Every combine raises the total price by one, and every split preserves it. Thus every play from $N$ units uses $M$ combines. The paper also gives this count.

## The rule

Let $\epsilon=1$ precisely when $g_1=1$ and the first occupied index $J$ above 1 exists and is congruent to 1 modulo 4. Otherwise put $\epsilon=0$. The first eligible $J$ is 5.

**Player 1 wins if $M+\epsilon$ is odd and Player 2 wins if it is even.** The specified player can force exactly that length. This includes $N=0,1$, where the starting player has no move.

Call the specified player the defender. Use the paper's priority order $C_3,C_2,C_4,C_5,\ldots$ followed by $C_1$ last, with these instructions.

1. If $\epsilon=1$, the priority move is $C_2$, and $x_1=x_2=2$, use $C_1$ instead. Call this the detour.
2. The detour leaves three 2s and no units. If the opponent leaves those three 2s in place, play $S_2$ immediately.
3. After the detour's split, any legal move works. Before a detour the defender uses only combines.

## 1. The controlled part of the play

Let $d=1$ when the defender moves next and $d=0$ on the other turns. Until a detour maintain

$$
 x_2\le 2+d,\qquad x_i\le i\ (i\ge3),\qquad
 C_j\text{ legal},\ j\ge3\ \Longrightarrow\
 K_j:=\sum_{u=2}^{j-1}x_u\le j-2+d .
\tag{1}
$$

Also maintain the following three facts.

* If $x_2=3$, there is a unit.
* On the opponent's turn, if $x_1=x_2=2$, there is no legal $C_j$ for $j\ge3$.
* If $\epsilon=1$ and $x_1=1$, the least occupied nonunit index, if any, is even.

They hold initially. The [turn-invariant proof](../no-split/PROOF.md) verifies (1) for any priority move by the defender and any reply, given the first fact above. The only place where that earlier argument used a start at a sequence term was to guarantee a unit when there are three 2s. We now supply the replacement for general starts.

Call $x_1=x_2=2$ a switch. So long as we are using combines, the remaining number $R$ of combines equals $M$ minus the turns already played. Our choice of winning seat implies

$$ R+\epsilon\equiv d\pmod2. \tag{2} $$

We first show the opponent **cannot** have the turn at a switch satisfying the second fact.

## 2. The forced chain at a switch

Suppose $x_1=x_2=2$ and there is no legal $C_j$ at $j\ge3$. Consider the hypothetical choice $C_2$. There is now one unit, no 2 and at least one 5. Before the move there were at most two 5s since $C_3$ was unavailable. No split is possible. The only possible further move is $C_4$, and it is possible only if there was no 5 before $C_2$ and box 4 was full.

In general, if the least occupied nonunit index is $j$, only $C_{j+1}$ can be available in this chain. If available it uses the unique coin at $j$ and the full box $j+1$, creating a coin at $j+2$. This cannot overflow $j+2$ since $C_{j+2}$ was previously unavailable. All moves above $j+3$ remain unavailable, and $C_{j+3}$ becomes available only if the old count at $j+2$ was zero. This proves the assertion inductively up to termination.

If the chain after $C_2$ has $m$ moves, the terminal word has $g_1=1$ and $J=3+2m$. Hence $\epsilon=m\bmod2$. But $R=1+m$, so $R+\epsilon$ is odd. By (2) it is the defender's turn, as claimed. The counterfactual use of $C_2$ here is legitimate because the terminal word and remaining combine count are independent of choices.

## 3. Preserving the three facts

We can now induct, proving the switch exclusion at each successive opponent node from the facts already established there.

**Availability of a unit.** Only $C_1$ can bring the number of 2s to three. The defender never does this under the priority rule because $C_2$ would take precedence. For the opponent to do it and exhaust the units would require exactly the forbidden switch. On opponent turns (1) already excludes every split.

**No higher combine at an opponent's switch.** The preceding priority move must have been $C_1$. Indeed $C_2$ leaves at most one 2, and $C_3$ also leaves at most one by $K_3\le2$. A higher move would have ignored an available $C_2$. Before that $C_1$ there was already one 2, so $C_3$ could not have become newly legal. Nothing higher changed and none was available before the move.

**Even least index.** Suppose $\epsilon=1$. The first move leaving one unit is either $C_1$, creating a 2, or $C_2$. In the second case it cannot remove the last two 2s, since that would require a switch. A defender choosing $C_2$ there would take the detour, and the opponent cannot be at a switch. Thus in both cases the least nonunit index is 2. While the unit remains and a move higher than $C_2$ removes the final coin at the lowest occupied nonunit index $j$, the move must be $C_{j+1}$. That empties the next box by (1) and creates a coin at $j+2$, preserving even parity. If the last unit were used the condition would cease to apply.

This closes the induction. If the ordinary phase ends with no combine, it is terminal, because a third 2 would have a unit available. When $\epsilon=1$ such an ending contradicts the even least index in the terminal word. Thus the detour is forced for the winning seat whenever required.

## 4. Why the detour adds exactly one turn

At the detour let $X$ be the board and $Y$ the result of the prescribed $C_2$ without the change of plan. By (1) for the usual priority rule, $Y$ satisfies the opponent version of (1), with $Y_1=1$ and $Y_2=0$.

**Every continuation from $Y$ is split-free.** All combines have index $i\ge4$. They leave the first two boxes fixed. The stronger bounds $K_j\le j-2$ persist regardless of priority. For a previously live $C_j$ the lower count cannot increase. A new $C_j$ cannot come from $C_{j-1}$, which would empty its lower input. It can only come from $C_{j-2}$ filling a previously empty box $j-1$. Then the new $K_j$ equals the old $K_{j-2}$ because box $j-2$ is emptied and the unit change below it cancels the new coin. Overflow is impossible, since overflowing box $i+1$ would require the old $C_{i+1}$ to be live with $K_{i+1}\ge i+1$. This proves the assertion for every turn.

In the actual play $C_1$ leaves no units and three 2s. The opponent can play $S_2$, reaching exactly $Y$ by the difference identity. Any other reply is a combine $C_h$ with $h\ge4$, since the originally prescribed $C_2$ had priority over every move except $C_3$, which was unavailable. That reply is also legal on $Y$. The defender now plays $S_2$, reaching the result of $C_h$ on $Y$. Thus one split has occurred and none further can occur.

There are exactly $M$ combines and exactly $\epsilon$ splits in every play following the strategy. This proves the winner rule.
