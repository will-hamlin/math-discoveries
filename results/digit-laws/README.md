# Gaussian summand counts and a one-third gap law

[Conjecture](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=6) · [Gap question](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=19) · [Proof](PROOF.md) · [Lean lemmas](lean/Audit.lean) · [Source and scope](STATUS.md)

Write an integer using $1,2,5,17,73,\ldots$, with $a_{i+1}=i a_i+a_{i-1}$. A digit at position $i$ can be as large as $i$, but then its predecessor must be zero. How do the number of summands and the gaps between them behave?

Choose a uniform integer in $[a_n,a_{n+1})$.

* **The Gaussian conjecture holds.** The number of summands has mean $n(n-1)/4+O(1)$ and standard deviation asymptotic to $n^{3/2}/6$. There is a joint local Gaussian law with the number of empty positions, which fluctuates on the much smaller scale $\sqrt{\log n}$.
* **The mean number of gaps of size at least three tends to exactly $1/3$.** This counts gaps per expansion. It is an expected count, so an expansion containing three such gaps contributes three.
* Size-one gaps have mean count $n-2\log n+O(1)$. Size-two gaps have mean count $\log n+O(1)$. The proof gives an exact finite formula for every size and the limiting joint distribution of the larger gaps. Their expected tail decays factorially.

The key observation is that the exceptional full digits pair up with the zero immediately below them. Fixing this matching makes every other digit independent.

## A small example

Take $39=5+2\cdot17$. Its indices are $3,4,4$ and its gaps are $1,0$. For $18=1+17$ the indices are $1,4$, giving one gap of size 3.

## Reproduce

~~~sh
python -B verify.py
python -B replay.py --recheck --negative
~~~

The first command compares the full joint histograms and all location-specific gap counts against greedy expansion of every positive integer through 137860. It also checks the tail formulas using exact rational bounds. Lean 4.33.1 with Std verifies the finite weighted recurrence, the gap counts and an explicit convergence bound for the one-third law. The probability and Fourier arguments are in the [written proof](PROOF.md). The negative control changes a gap count from 16 to 17.
