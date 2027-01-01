# An exact period of 96 in four-row Chomp

[Main result](README.md) · [State transition](tails.py) · [Independent checks](verify.py)

Does moving both long rows forward 112 squares preserve extension? It can change the answer arbitrarily far out, even with third row 11 and gap 3 fixed.

For every integer $k\ge0$,

* $(124+96k,121+96k,11)$ has the losing completion $d=6$.
* $(236+96k,233+96k,11)$ has no losing completion.

In fact the binary sequence asking whether $(b+3,b,11)$ extends has **least eventual period 96**. The [period-112 conjecture](https://arxiv.org/pdf/2604.25952v2#page=8) discusses statistical prediction as well as periodicity. These statements distinguish an exact translation rule from a statistical signal. The example makes no assertion about the paper's regression accuracy or the period of its serialized data.

## The finite state

Fix a cutoff $C$. Scan the second length $b=0,1,\ldots$. For each $0\le d\le c\le\min(b,C)$, record the gap $g=a-b$ for which $(a,b,c,d)$ loses, or $-1$ if none exists. Two different first lengths cannot both lose because the longer one could cut to the shorter.

Just before processing $b$, store the following information for each pair $(c,d)$.

* Mark the pair dead if some $1\le t<b$ gives a losing board $(t,t,\min(c,t),\min(d,t))$. This first-row cut works from every candidate.
* Otherwise store a set of nonnegative gaps $g$ for which a second-row cut to some $t<b$ leads to a losing board $(b+g,t,\min(c,t),\min(d,t))$.

For a live pair, choose the least nonnegative gap outside that set and outside the following two lists, ignoring $-1$ entries.

1. For each $e<c$, exclude the output at $(e,\min(d,e))$ in the current column.
2. For each $e<d$, exclude the output at $(c,e)$ in the current column.

At $b=0$ exclude gap zero as well. These lists handle all third- and fourth-row replies. Every smaller legal first length at least $b$ is excluded by a winning move in rows two through four. Every first cut below $b$ is nonwinning by the live condition. Consequently the chosen gap gives a losing board. Any larger first length can cut directly to it. This proves the recurrence by induction, using increasing $c$ and then increasing $d$ within each column.

To advance, a dead pair stays dead and a zero output makes its pair dead. Otherwise insert the output into the stored set, delete gap zero if present and subtract one from each remaining gap. If a new third length $c=b+1$ enters the table, inherit the updated state of $(b,\min(d,b))$ for each new $d$. All previous cuts encounter precisely that truncation.

At $b\ge\max(C,1)$ the update no longer depends on $b$. By the [reply bound](PROOF.md#a-separate-obstruction-for-wide-gaps), an output is at most $c+d+1$. Each stored gap is at most $c+d$. Thus there are at most

$$
\prod_{c=0}^C\prod_{d=0}^c(1+2^{c+d+1})
\le 2^{(C+1)(C+2)^2/2}
$$

states. The extra choice in each factor is the dead marker. In practice the first return is much earlier than this bound.

## The finite certificate

With $C=11$, the 78 stored entries before $b=68$ and $b=164$ are equal, entry for entry. Determinism proves repetition forever. On the resulting cycle, `verify.py` marks whether gap 3 occurs in the twelve outputs with $c=11$. It tests every cyclic shift from 1 to 95 and rejects all of them. Any eventual period would preserve this cyclic word, since each residue of the cycle occurs arbitrarily late.

The first example uses $b=121$. The second uses the same cycle entry as $b=137$ because $233-96=137$. These entries differ even though the inputs have the same $c$ and the same gap. A second implementation stores absolute first lengths and reconstructs all preceding replies without using a bit mask or the cycle. It agrees on all 20,566 entries through $b=270$.

Two shorter checks help interpret the paper.

* For $c=4$ and $b\ge8$, the possible gaps are $\{2,3,4\}$ for even $b$ and $\{4,5,6\}$ for odd $b$. Thus no exact classifier using only $c$ and the gap, even unreduced, works on all inputs. The alternating pattern for $(c,d)=(4,2)$ already appears in the 2002 literature.
* For $c=3$ and every $b\ge8$, the board $(b+3,b,3,2)$ loses. Every sufficiently large width has a four-positive-row example with $d/a$ arbitrarily close to zero. Hence a positive limit interpreted as applying to **every individual board** in either infinite width class cannot hold. The median question motivating the paper is different and remains open here.

Run `python -B tails.py` for the first-return table and `python -B verify.py` for both implementations. This is a finite computation with a written reduction to the game. The Lean proofs in this folder cover the extension bounds.
