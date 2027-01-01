# Who wins the nonconstant game?

[The question](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=20) · [Proof](PROOF.md) · [Lean classification](lean/Outcome.lean) · [Executable strategy](verify.py) · [Sources](STATUS.md)

Start with $N$ unit coins. Two players alternate combining and splitting coins according to the [rules](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=6) for $1,2,5,17,73,\ldots$. The last move wins.

**The winner can force the shortest game or exactly one more move.** Here is how to decide which.

1. Write $N$ greedily with denominations $a_0=a_1=1$ and $a_{i+1}=i a_i+a_{i-1}$, using only indices $i\ge1$. Call the digits $g_i$.
2. Compute $M=\sum_i g_i p_i$, where $p_0=p_1=0$ and $p_{i+1}=i p_i+p_{i-1}+1$. This is the shortest-game length.
3. Add **one** precisely when there is a single unit in this expansion and the smallest occupied index above 1 is $5,9,13,\ldots$.

An odd result means **Player 1** wins. An even result means **Player 2** wins. This is a strategy against arbitrary replies, including splits.

**First surprise.** At $74=1+73$ the minimum is 48. Player 1 can force 49 turns and win. The first starts needing the correction are $74,147,220,293,366,456$. In contrast $2366=1+2365$ needs no correction because the next index is 7.

## How to play

Use the first legal combine in the priority order $C_3,C_2,C_4,C_5,\ldots$, saving the unit combine $C_1$ for last. When the extra turn is required and the selected move is $C_2$ with exactly two units and two 2s, take $C_1$ instead. If the opponent leaves the three 2s, split them immediately. From then on any legal play works.

In [verify.py](verify.py), `solve(n)` gives the answer. On the winner's turns use `strategy(x, answer.extra)` with counts indexed from one, a dummy zero at the front and a spare zero box at the end.

~~~sh
python -B verify.py
python -B replay.py --recheck --negative
~~~

The first command runs unrestricted minimax through 150 units and explores all replies to the strategy on 507 starts, including every start through 500 and selected cases through 137862. The Lean 4.33.1 replay uses Std and the [earlier module](../no-split/lean/ExactLength.lean). It checks the strategy tree, the winning-seat equivalence including both directions, and the 74-unit counterexample to raw shortest-game parity. The negative control changes 49 to 48.
