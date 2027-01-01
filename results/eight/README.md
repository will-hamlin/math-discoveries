# Eight cards, 480 turns

A rule repeats every eight turns. The pattern it produces takes **480 turns** to repeat. A published formula gives an upper bound of **336**. We give a counterexample and a sharp replacement for the general period bound.

[Puzzle](puzzle.png) · [Three clocks](clocks.png) · [Solution](answer.png) · [Illustrated note](note.pdf) · [Post](POST.md)

## Try it

Start on turn $n=0$. Write the smallest unused nonnegative integer that is allowed. For this turn only, block every number from $n-2$ through $n+10$. One card can lift the block on a single number. Cycle through these eight cards in order, starting at card zero.

| Card | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Allow again | $n+8$ | — | $n+9$ | $n+7$ | — | $n+8$ | — | $n+7$ |

You write $8,12,11,0,1,2,3,4,5,6,7,18,\ldots$. Subtract the turn number from each answer. **How long is the shortest repeating pattern of differences?**

On an ordinary turn you write $n-3$. On the first three turns that would be negative. Each of those turns takes a number that a future turn would normally write, starting three separate chains. Here are the special turns through their first returns to the same card.

$$
\begin{array}{rcl}
0&\to 11\to 21\to 32 &\text{every 32 turns}\\
1&\to 15\to 25 &\text{every 24 turns}\\
2&\to 14\to 28\to 42 &\text{every 40 turns}
\end{array}
$$

The clocks use disjoint sets of card numbers. The first common return is $\operatorname{lcm}(32,24,40)=480$. The [short proof](EXAMPLE.md) shows why even an eventual period must be a multiple of 480.

## The corrected theorem

Let $G(n)$ be the number written. Allow any initial list of distinct nonnegative integers. After that list, exclude all past answers and a periodic set of offsets from $n$, then take the smallest remaining nonnegative integer. Let $p$ be the least period of the offset rule and $P$ the least eventual period of $G(n)-n$.

Let $-z+1$ and $w-1$ be the smallest and largest forbidden offsets, with $z,w$ positive, and put $m=z+w$. The largest possible ratio $P/p$, allowing the input period and the seed to vary, is

$$
\boxed{
K(z,w)=\max\left(\{m\}\ \cup\
\left\{\operatorname{lcm}(S): S\subset\mathbb Z_{>0},\
 |S|\le\min(z,w),\ \sum_{s\in S}s\le m-1\right\}\right).
}
$$

Take the lcm of the empty set to be one. The extra $m$ covers a rotation. The inequality in the sum allows spare slots. Both details matter.

For this example $z=3,w=11$. The printed constraint requires an exact sum of 13 and gives a largest lcm of 42. The corrected one admits $3+4+5=12$, giving 60. Our eight cards attain $8\cdot60=480$. The example also violates the second inequality in Theorem 5 when its first output is used as the seed.

The target is [Jens Askgaard, *INTEGERS* 21 (2021), G3, Theorems 4 and 5](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=28). [Jin Xu, p. 12](https://zenodo.org/records/25568313) previously identified rotation counterexamples to Theorem 4. The eight-card example still exceeds the bound with the rotation added. We make no claim to have reported the original error first. See [prior work and scope](STATUS.md).

[Proof of the general formula](PROOF.md) · [Verification map](LEAN.md)

## Check it

```sh
python -B results/eight/verify.py
python -B verify.py --eight
```

The first command uses Python's standard library. The second adds a clean Lean 4.33.1 replay using the mathlib cache in [formal](../../formal/). The [counterexample](lean/Eight.lean) itself imports only Std. The [sharp upper bound and attainment](lean/Optimal.lean) and [exact value 60](lean/Sixty.lean) use mathlib.
