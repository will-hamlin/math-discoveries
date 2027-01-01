# A million turns, reduced to five

Suppose each move removes one counter from one or two distinct nonempty piles. Write $D(x,n)$ for the number of turns under optimal play with piles $x$ and one distinguished pile of size $n$. Winning comes first. A winning player minimizes the number of turns, while a losing player maximizes it. A position with no moves has length zero. A player facing an even length loses, since the other player makes the last move.

## The shortcut

If $n$ is a largest pile and $M=\sum_i x_i$, then

$$
n\ge M-3\quad\Longrightarrow\quad D(x,n+2)=D(x,n)+2.
$$

Every game uses up all the counters. If $b$ turns take two counters and the remaining turns take one, then $M+n=D(x,n)+b$. So the theorem also preserves $b$.

For the puzzle, reduce 1,000,001 to 3. Only five counters are outside the distinguished pile. Since $3\ge5-3$, we can add back the 499,999 pairs. On the small board the following table gives the length left after each opening.

| Opening | Remaining piles | Length |
|---|---|---|
| Big pile only | 1, 1, 1, 1, 1, 2 | 5 |
| One singleton | 1, 1, 1, 1, 3 | 5 |
| Two singletons | 1, 1, 1, 3 | 5 |
| One of each | 1, 1, 1, 1, 2 | 4 |

Each line is small enough to check by backwards play. At each step choose the shortest even reply length if available, otherwise the longest odd one, and add one. The last line is the only winning choice and the game takes five turns. All four remaining boards still meet the bound. Their lengths increase by the same 999,998 turns. Hence the opening classification persists and the game lasts 1,000,003 turns. This leaves exactly three turns taking two.

At $n=M-4$ the conclusion already fails on six ones. Each turn consumes either one or two ones. The losing counts are multiples of three, and optimal play from six takes four turns. Increasing one pile to three gives the five-turn win above. The [six-pile result](../seven-piles/PROOF.md) credits the earlier example with a three. The special case of singletons beside one pile [also follows from earlier work](../../docs/counter-games-priority.md#37-a-large-pile). We prove the threshold for arbitrary other piles.

## Why it works for any number of piles

Write $a\star b$ for the better reply length, with the preference rule above. Define

$$
J(x,n)=D(x,n)\star D(x,n+1).
$$

A move on one of the other piles may be combined with removing a counter from the distinguished pile. A move on two of the other piles must be played alone. These are precisely the two edge types of the [graph theorem](GRAPH.md). Its transfer step is the reason for keeping two adjacent lengths together.

We prove by induction on $M$ the following auxiliary assertion for $n\ge2$, $n\ge\max x$, $M\le n+4$.

$$
J(x,n+2)=J(x,n)+2,\qquad D(x,n+3)=D(x,n+1)+2.
$$

Take the interior case $n>2$ and $n>\max x$. Every child $y$ obtained by a move among the other piles has maximum at most $n-1$, and sum at most $M-1$. We can use the assertion for $y$ at both $n-1$ and $n$. Together these give the two paired equalities and the two ordinary equalities needed in the [transfer step](lean/Transfer.lean), with $m=n-1$. This proves the assertion at $x$. No induction on the distinguished pile alone would justify the move that reduces only that pile.

For the desired identity at $n\ge3$ and $n>\max x$, use the second equality with $n-1$ in place of $n$. The new bound is exactly $M\le n+3$.

## The two boundary cases

We must still prove the auxiliary assertion at $n=2$ or $n=\max x$, as well as the original assertion at $n\le2$ or $n=\max x$. Write $p=\max x$ and remove that pile to leave a list $w$. The case of no other piles is immediate. Denote the length on $w,p,q$ by $F(w,p,q)$. Permuting the ordinary piles and interchanging the last two piles preserve length. See [Permute](lean/Permute.lean) and [Mirror](lean/Mirror.lean).

For $n\le2$, we have $p\le n$ and $\sum w\le n+4-p$. This leaves at most four counters, with one possible extra list of five ones when $n=2,p=1$. At a tie $p=n$, the sum of $w$ is at most four for any $n$. The following diagonal identity removes the unbounded part of the tie.

**Diagonal identity.** For $\sum w\le4$ and $p,q\ge4$,

$$
F(w,p+2,q+2)=F(w,p,q)+4.
$$

First take $p=4$ and $4\le q\le9$. This is a finite table check. When $q\ge10$, apply the [graph theorem](lean/Height.lean) with $q$ as the counter. At $p=4$ the other piles have total at most 8, so use the length identity starting at $q-2$. At $p=6$ they have total at most 10, so use it starting at $q$. This reduces the diagonal comparison to $q-2$. Symmetry also covers $q=4$.

For $p,q>4$, both piles remain at least four after any move. Match each move before and after adding two to both. By induction on the total, all successor lengths have increased by four. Their parities and ordering are unchanged, so the parent length has increased by four as well. This proves the [diagonal identity](lean/Diagonal.lean).

At a tie, the only four lengths we need are $F(w,n,n+i)$ for $i=0,1,2,3$. For $n\ge6$, remove two from each of the last two piles. All four lengths fall by four. This preserves both comparisons, since $\star$ commutes with adding an even number. It remains to check $n\le5$.

The [table](lean/Table.lean) lists all ordered positive lists of sum at most four, plus five ones, with $0\le p\le6$ and $0\le q\le11$. In the formal representation a list entry $i$ encodes a nonempty pile of size $i+1$. The two distinguished coordinates are stored literally. There are $17\cdot7\cdot12=1428$ entries. The [kernel computation](lean/Rows.lean) verifies the optimal play rule at each entry. [CheckTable](lean/CheckTable.lean) proves that the table is closed under moves and agrees with the recursive lengths. [Border](lean/Border.lean) checks the boundary equalities. [Sharp](lean/Sharp.lean) completes the induction and verifies the puzzle.
