# Why the three biggest piles can grow

Sort the six nonnegative pile sizes in increasing order, allowing ties. On each turn take one counter from each of exactly three nonempty piles. No move means a loss. Use **P** for a position that loses for the player about to move. This means precisely that no legal move leads to P. Each move reduces the total by three, so this recursion determines P uniquely.

## The result

[Chikin, Gurvich, Knop, Paterson and Vyalyi, INTEGERS 21 (2021), G4, p. 7](https://math.colgate.edu/~integers/vg4/vg4.pdf#page=7) conjectured that adding two counters to each of the three largest piles preserves P whenever the total is 0 or 1 modulo three. **Both statements hold.**

We also classify every fixed sorted vector of nonnegative additions that preserves P in both directions on an entire input class. Define

```
U = (1,1,1,1,1,1)     W = (0,0,0,2,2,2)
V = (0,0,2,2,4,4)     E = (0,0,0,0,0,2).
```

Write C for all sums of nonnegative integer multiples of U, V and W. Additions are made in sorted order. The output total may have any remainder.

| Remainder of the input total | All such additions |
| --- | --- |
| 0 | C |
| 1 | C or C + E |
| 2 | Multiples of U |
| Unrestricted | Multiples of U |

The last two lines have a short common obstruction once the first two are understood. E changes the input class from 1 to 0, so permission to use it once gives no reason to use it twice.

## Why gaps suffice

Consider a move on sorted piles. Within a group of tied piles, reducing its first few members produces the same multiset as reducing any equally large subset. Unequal neighbors differ by at least one, so reducing the larger one by one cannot reverse them. Thus every move can be represented by an already sorted output with each coordinate unchanged or one smaller, and with total down three. The converse is immediate. This is the [formal game](lean/Goal.lean).

Adding U preserves P. If x is P, any move from x + U admits a reply on exactly the three other piles, returning to x. The sorted intermediate board is also one step from x in this sense. If x has a move to a P board y, play the same move from x + U to y + U. Induction on the total proves y + U is P. The source already gives the stronger uniform-shift theorem for the full game value.

Remove the common minimum. Call the successive differences a, b, c, d, h. The piles are now

```
0, a, a+b, a+b+c, a+b+c+d, a+b+c+d+h.
```

A move selects three of the last five, with indicator bits i, j, k, l, m. The new gaps are

```
a-i, b+i-j, c+j-k, d+k-l, h+l-m.
```

All five must be nonnegative. This tests both legality and sorted order. The [move lemmas](lean/Game.lean) establish both directions.

## The winner without search

Compute these **signed** integers.

```
Q = 2a+b-d         X = Q-3a         Z = X-2h
p = 3 if a is odd and b is even, otherwise 0
F = Q-p
```

The remainder is (Q+h) mod 3. For remainder 0 or 1 use this test, reading the first applicable row.

| Condition | The row passes when |
| --- | --- |
| h = 0 or Z ≥ 0 | h is even |
| Otherwise, X > 0 | X ≡ 1 modulo 4 |
| Otherwise | F ≡ 1 modulo 6 |

If F is positive and odd and the row passes, the position is P exactly when a+c is odd. In all other cases it is P exactly when a, b and c are all even. The [Lean expression](lean/Formula.lean) uses natural subtraction with a floor at zero for Q, F and X. That gives the same test because F must be positive and the second row needs X positive.

**This is why adding W works.** It increases c by two. Only the parity of c enters the test. Adding V increases b and d by two each, keeping Q, X and the parities unchanged. These operations preserve the input remainder.

For E, assume remainder 1. Only h changes, by two. If the applicable row changes, it goes from the first row to one of the other rows. Suppose F is positive and odd. When X ≤ 0 the change requires h = 0. Then F ≡ 1 modulo 3 and its oddness gives F ≡ 1 modulo 6. When X > 0 the change requires 0 ≤ X-2h < 4. Since X-2h ≡ Q+h ≡ 1 modulo 3, we get X = 2h+1. The second row therefore agrees with the first. See [the bridge lemma](lean/Extra.lean).

## A finite proof for infinitely many boards

Let the local test at a row of gaps ask whether the proposed P label is equivalent to having **no** legal move to a proposed P label. It only examines this row and its ten possible moves. We prove it holds at every row by reducing large rows to smaller rows with the same local test. Induction on the game total then proves the formula.

Here is the information a reduction must preserve.

* Keep the parities of a, b, c and h, the zero tests on a, b, c and d, the value of min(h,2), and the remainder.
* Keep Q exactly, or keep both Q values at most 0, or keep both at least 7 and equal modulo 6.
* Keep X exactly, or keep both X values at most −3, or keep both at least 4 and equal modulo 4.
* Keep Z exactly, or keep both Z values at most −4, or keep both at least 3.

Legality is identical at such rows. Under any common move Q decreases by 3−2l−m. The changes of X and Z are the same at both rows and each lies between −3 and 3. For instance, two Q values of at least 7 remain at least 4, so either possible p still leaves F positive. The bounds on X and Z similarly protect their sign tests, including zero on the correct side. The small h test protects the question whether a new h can be zero. Thus the label of the current row and every legal child agrees. The precise inequalities are in [Ranges](lean/Ranges.lean) and [Carry](lean/Carry.lean).

Apply the first possible reduction below. Each decreases the sum of gaps and preserves the information above by substitution.

| When | Subtract |
| --- | --- |
| c ≥ 3 | 2 from c |
| b,d ≥ 3 | 2 from both b and d |
| a,b ≥ 3 and Q ≥ 13 | 2 from both a and b |
| a ≥ 12, b ≤ 2, d ≥ 5 | 2 from a, 4 from d |
| a ≥ 12, b ≤ 2, d ≤ 4 | 6 from a |
| d ≥ 2a+b+10 | 6 from d |
| a,d ≤ 2, b ≥ 21, h ≥ 8 | 12 from b, 6 from h |
| a,d ≤ 2, b ≥ 33, h ≤ 7 | 12 from b |
| h ≥ 8, b+16 ≤ a+d+2h | 6 from h |

When nothing applies, a ≤ 11, b ≤ 32, c ≤ 2, d ≤ 2a+b+9 and h ≤ 23. At least one of b,d is at most two. The third and last three tests also rule out the omitted parts of the [finite box](lean/Box.lean). For instance, b ≥ 21 forces d ≤ 2 and then a ≤ 2. The seventh and eighth tests bound h and b in that case. The last test bounds h when b < 21. The [reductions](lean/Shrink.lean) and [coverage proof](lean/Local.lean) check all of this arithmetically.

The kernel verifies 9,639 local tests of remainder zero and 9,570 of remainder one. The [induction](lean/Answer.lean) now proves the proposed label is the true outcome. The [independent script](verify.py) repeats every test using actual pile selections followed by sorting.

## The part of remainder two that we need

When a ≤ 8 and Q ≤ 16 these restrictions persist under play. We give an exact, bounded lookup for this whole region, even with unbounded b, c, d and h. For Q ≤ 0 use the all-even test on a,b,c. For 1 ≤ Q ≤ 16 use five indices.

1. Keep a and Q.
2. Write M = min(b,d). Keep 0 and 1. Replace any larger M by 2 if even or 3 if odd.
3. Keep c = 0 separately. Replace positive c by 1 if odd or 2 if even.
4. Use g = min(⌈h/3⌉,4).

The order a, Q−1, reduced M, reduced c, g gives a row-major array of shape 9 × 16 × 4 × 3 × 5. A set bit means P. For each used cell [book.py](book.py) solves a representative directly. Set b = M + max(0,Q−2a), d = M + max(0,2a−Q) using the reduced M and choose h from 0 through 12 with the right index and remainder. The [constant](lean/Tail.lean) can be rebuilt in a few seconds. Its provenance is unnecessary for the formal proof since the kernel verifies the local identity for the labels themselves.

For that verification decrease c by two when c ≥ 4, h by three when h ≥ 14, both b and d by two when both are at least five, or d by three when d ≥ 2a+b+4. In the last case Q stays nonpositive through the move. In the other cases the reduced indices agree both before and after every legal move. For instance after reducing h, each possible next h is still at least ten. The [transport argument](lean/TailCarry.lean) leaves a [box](lean/TailBox.lean) with b ≤ 20, c ≤ 3, d ≤ 2a+b+3, min(b,d) ≤ 4 and h ≤ 13. There are 16,740 local tests here. [Induction on total](lean/TailLocal.lean) gives the claimed lookup.

There are two useful consequences.

* Throughout this region W changes the winner exactly at reduced piles (0,7,7,7,7,10). Indeed positive c keeps its index. Comparing indices 0 and 2 gives just a=7, Q=14, reduced M=0, g=1. The remainder forces h=3 and b=d=0. Every reduced board of total at most 38 is in this region since the total is 5a+4b+3c+2d+h. This proves [minimality](lean/Minimal.lean), including the positive version obtained by adding U.
* At gaps (7,b,c,b,3) the result is P precisely when b=c=0. This [obstruction](lean/Obstruction.lean) has no bound on b or c. The related [puzzle](lean/Puzzle.lean) checks the ten sorted children of (1,8,8,10+2k,10+2k,13+2k). Only (1,7,8,9+2k,9+2k,13+2k) is P. The two eights give the two labelled choices.

## Why the list is complete

Let a candidate addition have successive gaps u,v,w,s,t. Its common minimum is irrelevant. Suppose it works on one fixed input remainder.

Take h so large that the largest pile exceeds the sum of all the others, both before and after the addition. Increasing that pile further has no effect. Each turn consumes at least two counters elsewhere, so the pile stays available while needed. This also follows by [induction on moves](lean/Far.lean). We can choose h with any input remainder. If either position has remainder two, increase its last pile by one to use the formula. For sufficiently large h, only the last two rows of the formula apply, so h drops out. Write L(a,b,c,d) for this limiting test.

Consequently translating the four arguments of L by u,v,w,s preserves L everywhere. **This** equality may be iterated even if the original addition changes the remainder. Apply it first at (0,0,0,2u+v). Both Q values are nonpositive, so u,v,w are even. Write Δ = 2u+v−s and apply the equality twelve times to each of the following probes.

| Assumption | Starting gaps (a,b,c,d) | Contradiction |
| --- | --- | --- |
| Δ > 0 | (4v+2,0,0,8v+9) | Q goes from −5 to a positive number congruent to 1 modulo 6 while X stays negative. The even triple stops losing. |
| Δ < 0 | (2,0,0,3) | Q goes from 1 to negative and the even triple becomes losing. |
| Δ = 0, u > 0 | (0,5,1,0) | Q stays 5 while X goes from 5 to negative. The odd c stops giving a loss. |

Hence u=0 and v=s. To pin down t it now suffices to test four small boards.

| Input remainder | Boards | Necessary t |
| --- | --- | --- |
| 0 | (0,1,2,2,2,2) | 0 |
| 1 | (0,2,2,2,2,2) and (0,1,6,6,6,6) | 0 or 2 |
| 2 | (0,1,1,2,2,2) | 0 |

For these tests the translation increases b,d by the same even v and c by an even w. Q stays at most 9. The two formulas only need to distinguish 0 and positive even additions for v,w. Any t ≥ 10 can be replaced by 10, 11 or 12 according to its remainder. Thus the [four finite tests](lean/Trial.lean) cover all translations. On remainder two apply the obstruction above with b=v,c=w. It forces v=w=0.

This proves [all three input cases](lean/AllInputs.lean). The separate [same-remainder proof](lean/Classification.lean) also derives the unrestricted result directly. These claims concern normal play and the identity of the winner. They make no assertion that the full Sprague-Grundy value is preserved.
