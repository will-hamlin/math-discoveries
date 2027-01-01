# The smallest move lists preserving every winner

There are $n\ge1$ labeled piles with positive caps $c_1,\ldots,c_n$. In the full game a turn takes between 1 and $c_i$ counters from **every** pile $i$, without overdrawing. The choices are independent. No legal move means a loss. A reduced game permits only a fixed subset of those vectors.

Put $K=\max_i c_i$ and $w_i=c_i+1$. For a board $x$ define

$$q=\min_i\lfloor x_i/w_i\rfloor,\qquad r_i=x_i-qw_i,\qquad V(x)=\min_i r_i.$$

Subtracting the same number $q$ of groups in every coordinate matters. The individual remainders $r_i$ need not all be less than $w_i$.

## Full game and a smallest list

For each $1\le t\le K$ keep the move $u_i(t)=\min(t,c_i)$. This leaves $K$ different moves. Any list between these and the full list has Sprague-Grundy value $V(x)$ on every board.

**Equal labels cannot be connected.** On any allowed move, $q$ cannot increase. If it stays put, every remainder strictly decreases. If it drops, every remainder strictly increases because each subtraction is smaller than $w_i$. Either way the minimum changes.

**Every smaller label is reachable.** Fix $0\le j<V(x)$. Let $e_i=r_i-j$, all positive. At least one $e_i$ is at most $c_i$ since some $r_i<w_i$. Among those that fit, take the smallest $e_i$ as $t$. Then $u_i(t)\le e_i$ in every coordinate, with equality somewhere. The move keeps $q$ fixed and leaves minimum remainder $j$.

This is the minimum-excluded rule, proving the formula. It also constructs a winning move whenever $V>0$ by taking $j=0$. Adding $w$ any number of times preserves the label. The range is exactly $0,\ldots,K$. Some remainder is at most its cap, and a board with $j$ in every pile for $0\le j\le K$ has $q=0$ and value $j$.

**Lower bound from outcomes alone.** Suppose a subset preserves every winner. For every pile $i$ and every $1\le j\le c_i$, start with $j$ there and $w_h$ at each other pile $h$. The board has positive value and $q=0$. Any move leaves $q=0$, and only pile $i$ can be emptied. A winning move must therefore remove $j$ from pile $i$. In particular a pile with cap $K$ forces at least $K$ distinct moves.

## Every optimal list

Fix a pile $p$ with cap $K$. In any optimal list there is exactly one move for each possible amount in that pile. Sort the rows by that amount, from 1 through $K$. Read each column as a word.

**Characterization.** An optimal list preserves all winners exactly when every column uses all amounts from 1 to its cap, and their first appearances occur in increasing order. Under these conditions it also preserves all Sprague-Grundy values.

*Necessity.* Coverage follows from the lower bound. Suppose row $t$ in column $i\ne p$ has an entry bigger than $j$, but $j$ has not yet appeared in this column. Put $t$ in pile $p$, $j$ in pile $i$, and $w_h$ in every other pile. The board wins with $q=0$. To leave a loss, one must empty $p$ or $i$. Row $t$ is illegal because it overdraws $i$. No earlier row can empty either pile, and later rows overdraw $p$. This is a contradiction.

*Sufficiency.* For a desired lower label $j$, form the positive excesses $e_i$ as above. Choose the earliest row where any column equals its own $e_i$. Coverage guarantees such a row. No column can be above its own excess there, since then its excess would have appeared in an earlier row. This is a legal move to label $j$. The common argument excluding equal labels finishes the proof.

### Counting the lists

In a column of length $K$ using $c$ labels, group row indices by equal labels. The order condition means the groups are numbered by their least elements. Conversely any partition into $c$ nonempty blocks yields exactly one such column by this numbering. The columns may be chosen independently and the sorting column is forced. Thus the number of optimal lists is

$$\prod_{i=1}^n S(K,c_i),$$

where $S(K,c)$ denotes a Stirling number of the second kind. For caps 10 and 9, the nine blue groups consist of one pair and eight singletons. There are $\binom{10}{2}=45$ choices. These count different sets of move vectors, with pile labels fixed.

## Formal scope

[Dial.lean](lean/Dial.lean) proves the residual formula, periodicity and the construction. Its positive parameter $t$ may exceed $K$, which then just repeats the final move. [Few.lean](lean/Few.lean) proves that every amount is necessary, gives the exact range and verifies the two concrete lists on all boards. [Words.lean](lean/Words.lean) proves the characterization with a distinguished coordinate that distinguishes rows. It also constructs the lower-label moves under the order criterion. The count is the elementary bijection above. [Replay instructions](README.md#check-it) include the existing [height definitions](../height-test/lean/Height.lean).
