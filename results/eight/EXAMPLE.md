# Why 480 is exact

Write $G(n)$ for the least unused nonnegative integer outside the forbidden set on turn $n$, starting at zero. Take no seed. The rule on [the first page](README.md) forbids offsets $-2$ to $10$, except that the offsets in the following list are exempt on their respective turns modulo eight.

$$
8,\ 11,\ 9,\ 7,\ 11,\ 8,\ 11,\ 7.
$$

Here $11$ means no exemption in the blocked interval. Call this list $b$. Its least forcing period is eight because only one card exempts $9$.

## Three disjoint schedules

Call a turn special when it is in one of the following residue classes.

| Period | Special turns modulo that period | Card numbers in order |
| ---: | --- | --- |
| 32 | $0,11,21$ | $0,3,5$ |
| 24 | $1,15$ | $1,7$ |
| 40 | $2,14,28$ | $2,6,4$ |

On a special turn $n$, set $G(n)=n+b_{n\bmod 8}$. Otherwise set $G(n)=n-3$. We verify that this prescription is the greedy rule.

Within each schedule the successor of $n$ is exactly $n+3+b_{n\bmod 8}$. This takes eight checks, including the three jumps into the next copy of a schedule. The card numbers are disjoint. Thus every special turn except $0,1,2$ has exactly one special predecessor. A number $y\ge0$ is due on turn $y+3$. It is written once, on that turn if ordinary and at its unique predecessor if special. This also proves that every number below $n-3$ has been used by turn $n$.

If $n$ is ordinary, $n-3$ is unused and allowed. If $n$ is special, $n-3$ is used or negative. The first allowed number above it is $n+b_{n\bmod 8}$, which is unused by the unique-predecessor argument. Hence the prescription always picks the smallest permitted unused number.

The offsets repeat from the beginning with period 480. Offset $9$ occurs exactly on turns congruent to 2 modulo 40. Thus every eventual period is divisible by 40, hence also by eight, so it preserves the card. On card zero, offset $8$ occurs exactly on turns divisible by 32. On card one, offset $11$ occurs exactly on turns congruent to 1 modulo 24. The period must be divisible by all three lengths. Their lcm is 480.

## Comparison with the printed results

In [Askgaard's notation, pp. 2–3](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=3), $\underline M=-3$, $\overline M=11$, $M=14$, $p=8$, $\bar p=480$ and $\widetilde P=0$.

* [Theorem 4, p. 28](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=28) asks for the largest lcm of at most three positive integers with sum exactly 13. The maxima for one, two and three parts are 13, 42 and 35 respectively. The overall maximum 42 is attained by 6 and 7. Thus the proposed inequality gives $480\le42\cdot8=336$.
* For [Theorem 5, p. 32](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=32), keep the same rule and use the first value $[8]$ as the seed. Nothing changes. The seed length is $L=1$ and $\widehat K=8-1=7$. The second inequality, applicable since $M\ge11$, gives $\widetilde P-L+\bar p\le42\cdot8+7$, or $479\le343$. This does not test the first inequality adversely.
* Even allowing the full rotation of length 14 leaves the proposed multiplier at 42. The shortest repair for these parameters is to permit **unused space** in the sum. Lengths $3,4,5$ sum to 12 and have lcm 60.

[Eight.lean](lean/Eight.lean) verifies the greedy condition and least period, including arbitrary preperiods. [Sixty.lean](lean/Sixty.lean) proves the maximum for this band. The [general proof](PROOF.md) explains why both changes to the maximum suffice.
