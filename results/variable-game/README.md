# Every possible length of the nonconstant game

[Question](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=20) · [Proof and algorithm](PROOF.md) · [Source and scope](STATUS.md) · [Lean](lean/Audit.lean) · [Python](verify.py)

In the game on $1,2,5,17,73,\ldots$, the [original rules](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf#page=6) let you combine neighboring denominations or split a surplus of equal coins. What is the best possible upper bound on the number of moves?

**Exact maximum.** Treat joining two units as a split. Play any available split, otherwise take the legal combine with smallest index. Repeat to the end. Every longest play uses exactly this multiset of moves. The proof also gives a way to compute the answer in a linear number of integer operations in the number of digits.

**All lengths.** From units, choosing the highest available input index gives the minimum. Every integer between the minimum and maximum occurs. At $10^{100}$ units, for example, the maximum is $10^{100}-1335$.

**Sharp error.** Let $L(N)$ be the maximum length from $N$ units. For every $r\ge1$,

$$
\max_{0\le N<a_{r+1}}\bigl(N-L(N)\bigr)=1+\binom{r}{2}.
$$

The digits $1,1,2,3,\ldots,r-1$ attain equality. These are also the [worst digits for the shortest-game estimate](../combine-constant/PROOF.md).

**Extension.** The endpoint policies and interval theorem hold for every sequence $a_{i+1}=b_i a_i+a_{i-1}$ with $a_0=a_1=1$ and arbitrary positive integer coefficients $b_i$, using the split outputs in the proof. The maximum policy works from any finite board. From a general board one length can be missing between attainable lengths, but never two consecutive ones.

## Reproduce

~~~sh
python -B verify.py
python -B replay.py --recheck --negative
~~~

The first command compares with literal move trees for the original sequence and 81 periodic sequences, and tests the sharp error on all starts below 16937. The second uses Lean 4.33.1 and Std to check both policies, the unit-start interval, the exact coin identity and the general termination and exchange arguments. The negative control changes a potential weight by one. The fast algorithm, sharp error and arbitrary-board bound on holes have written proofs.
