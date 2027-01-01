# The constant behind 0.6601

[Question and table](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=20) · [Proof](PROOF.md) · [Source and scope](STATUS.md) · [Lean statements](lean/Audit.lean)

In the nonconstant Zeckendorf game, how many moves does the shortest play take from $N$ units? Bołdyriew et al. found an exact recurrence and estimated the limiting slope at about 0.6601. The slope is

$$
\lim_{N\to\infty}\frac{M(N)}N
=\frac{e^2-I_0(2)}{2(I_0(2)+I_1(2))}
=0.66010045281099675487417263306663507529\ldots
$$

Here $I_i$ is the modified Bessel function of the first kind. A two-line recurrence computes rigorous bounds. Start with $(a_0,a_1)=(1,1)$ and $(p_0,p_1)=(0,0)$ and repeat

$$ a_{i+1}=i a_i+a_{i-1},\qquad p_{i+1}=i p_i+p_{i-1}+1. $$

At each step $p_i/a_i$ underestimates the slope by at most $1/(i a_i)$.

**Which inputs give the worst error?** Among $0\le N<a_{r+1}$ there is exactly one maximizer of $\alpha N-M(N)$, where $\alpha$ denotes the slope. Its digits from low to high are $1,1,2,3,\ldots,r-1$, truncated to $r$ places. The maximum is $r-\log r+C+O(1/r)$ for an explicit constant $C$.

## Reproduce

~~~sh
python -B verify.py
python -B replay.py --negative --recheck
~~~

The first command checks 90 decimal places from two independent rational enclosures and exhausts all starts below 137861. The second uses Lean 4.33.1 with Std and the [no-split definitions](../no-split/lean/ExactLength.lean). It checks the integer enclosures, finite adjoint identity and unique maximum for every later rational approximant. The real-series evaluation and passage to the limit are in the written proof. The negative control changes $p_{10}$ by one.
