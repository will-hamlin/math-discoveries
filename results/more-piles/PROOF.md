# A sharp length law for slow Moore Nim

Choose one through k distinct nonempty piles and remove one counter from each. Play ends when there are no counters. The last player wins. The winner minimizes the remaining number of turns and the loser maximizes it. Write D for that length, also known as Smith remoteness. An even value means the player to move loses.

The results below hold for every integer k ≥ 2 unless otherwise stated. We allow zeros and any finite number of piles. The proof is formalized in Lean, including normalization, the finite certificates and their connection to the original rules.

## Results

1. **A short calculation.** If the total S is at most 3k+2, four counts and S determine D by the formula below. The same calculation applies to a larger region that allows arbitrarily tall piles. At total 3k+3 a row of singletons breaks the stated classification of losing boards. This is sharpness for this classification.
2. **A sharp shift.** Designate a largest pile of size n. Let M be the total of the others. If M ≤ n+2k−1, then D increases by exactly two when n goes up by two. Even if M ≤ n+2k, the winner is unchanged except when n = 1 and M = 2k+1. Then the length goes from four to five. Empty piles have no effect.
3. **Independent piles.** For k ≥ 3, leave two piles of sizes p and q unrestricted and assume the remaining piles total at most 2k. Raising q by two adds two turns as soon as q ≥ 3, even if p is much larger. At k = 2 the boards (1,1,1,4,3) and (1,1,1,4,5) have lengths 8 and 9. A different version works for every k ≥ 2. The other piles together may total up to 3k−1 if only one pile of size at least three is to be raised.
4. **Examples.** With m piles of size two and 2m ≤ 3k+2, the length is 2m for m ≤ k, four for m = k+1, and 2m−2 for m ≥ k+2. With 2k+1 singles and a pile of size 3+2t for t ≥ 0, the length is 5+2t and the only winning type of move uses the large pile and exactly one single.

[CapGame](lean/CapGame.lean) defines the game. [AllCaps](lean/AllCaps.lean), [Example](lean/Example.lean) and [Cliff](lean/Cliff.lean) contain the conclusions. [STATUS](STATUS.md) explains the connection to the literature.

## Four counts

Let O count the odd piles and E count the **positive** even piles. Let U count odd piles of size at least three and V count even piles of size at least four. Put

* F = O + 2E,
* W = F + U,
* H = W + U + V,
* G = the sum of the pile sizes clipped at four.

Here clipping at b means replacing each size i by min(i,b). Thus W and H are the totals clipped at two and three. The region we use has

> H ≤ 3k+2, and at least one of W ≤ 2k+2, 2(U+V) ≤ k+1, or G ≤ 3k+3.

It contains every board of total at most 3k+2. It is closed under moves because W, H, G and U+V cannot increase. For k ≥ 5 it contains every board satisfying W ≤ 2k+4 and H ≤ 2k+6. Indeed, if W ≥ 2k+3, then U+V ≤ 3. See [Counts](lean/Counts.lean).

### The losing boards and their lengths

| Class | Test | D |
| --- | --- | --- |
| A | O = 0, E ≤ k | S |
| A | O = 0, E = k+1 | S+2−2k |
| A | O = 0, E ≥ k+2 | S−2 |
| B | O = k+1, E = 0 | S+1−k |
| C | O > k, F = 2k+2, U = 0 | S+2 max(E,1)−2k |

### The winning boards

For a board outside the table, minimize the child length over the following available choices, then add one. Each bullet gives one specific move. There is no search over subsets.

* **To A** when 1 ≤ O ≤ k, touch every odd pile. The new total is S−O and the new even count is E+U.
* **To B** when O+E ≥ k+1, E+U ≤ k+1 and k+1 < F ≤ 2k+1, touch all positive even piles and remove O+E−k−1 singles. The new total is S+k+1−F.
* **To C**, put j = W−2k−2. Require j ≥ 0, 1 ≤ j+U ≤ k and j+U+V ≤ O+E. Put b = min(j,E−V) and e = E+U−b. Require 2e ≤ k+1. Touch every large odd pile, b twos and j−b singles. The new total is S−j−U and the new even count is e.

The [executable formula](lean/Formula.lean) and its [Python version](verify.py) use this calculation. The number of arithmetic operations after computing the counts is bounded independently of k and of the number of piles.

## Why the calculation works

A move touches a singles, b twos, c larger odd piles and d larger even piles, for a total of t = a+b+c+d. These counts are feasible precisely when they are nonnegative, a+U ≤ O, b+V ≤ E, c ≤ U, d ≤ V and 1 ≤ t ≤ k. After such a move,

> O′ = O−a−c+b+d, E′ = E+c−b−d, U′ = U−c+d, F′ = F−t+2c.

[Tally](lean/Tally.lean) proves both directions. Substitution rules out a move between any two of A, B and C, including a move within one class. For instance, starting in C, every move reduces F since c = 0. At most k of the more than k odd piles disappear, and to reach B all even piles would have to be touched and F would have to drop by k+1.

Conversely, every board outside the classes has a move into one. For 1 ≤ O ≤ k use A. For O > k and F ≤ 2k+1 use B. Here H ≤ 3k+2 implies E+U ≤ k+1. The excluded equality F = k+1 would already be B. In the remaining case O > k and F ≥ 2k+2, set j as above. Since the position is outside C, j ≥ 1. We have U ≤ j and j+U+V ≤ k by the bound on H. Also 2(U+V) ≤ k+1, because W > 2k+2 and G ≥ F+2(U+V). If b uses every two, e = U+V. If b = j, then e = 2k+2−O−E, and 2(O+E) = O+F ≥ 3k+3. In either case the move to C works. This proves the outcome classification by induction. See [Classes](lean/Classes.lean).

All moves to A and B have the totals given above. For C, U′ = 0 forces c = U and d = 0. Then F′ fixes a+b = j. Because the C score is nondecreasing in E′ at fixed total, taking as many twos as possible minimizes it. This proves the winning formula once the losing lengths are known.

### Certifying the losing lengths

Give a losing board the candidate length r from the table. We need two statements. Every opening permits a reply to a losing board of length at most r−2. If r is positive, one opening forces every winning reply to leave at least r−2. Induction on the total then gives equality. The following choices suffice.

| Starting class | Reply after any opening | Opening that forces the lower bound |
| --- | --- | --- |
| A with E ≤ k | Return to A | Touch one pile |
| A with E = k+1 | Return to B by touching every missed pile | Touch one two |
| A with E = k+2 | Return to A | Touch two twos |
| A with E ≥ k+3 | Return to A | Touch one two |
| B | Return to A | Remove one single |
| C | Return to B when at least k+1 nonempty piles remain, otherwise to A | Remove k singles |

Where a two or single is prescribed, the bound H ≤ 3k+2 ensures the required piles exist. For example, when E ≥ k+3 in A, the opening creates one single among E−1 even piles. Returning to A clears it. B requires too many changes. To reach C after touching j twos and singles, at least 2k+2−E positive even piles would remain, and 2E ≤ 3k+2 makes that too many for C. The reply to A leaves E−1 ≥ k+2 positive even piles, hence the two-turn decrease. The full inequalities for all rows follow by inserting the move equations in the score table. [Quick](lean/Quick.lean) and [Delay](lean/Delay.lean) check them separately. [Scores](lean/Scores.lean) supplies the induction and [Formula](lean/Formula.lean) proves the minimization.

A row of 3k+3 singles lies in none of the three classes. On each pair of turns the second player can make the two removals add to k+1. Every first turn leaves between 2k+3 and 3k+2 singles, and the only reachable losing count is 2k+2. The game therefore lasts six turns. See [total_sharp](lean/Example.lean).

## From local calculations to arbitrary piles

When a pile grows from n ≥ 3 to n+2 and both boards are in the region, the losing classification and the losing lengths shift as claimed. On a winning board the touched pile is still of size at least two after the move, so every losing child corresponds to one with the same class and two extra turns. For n = 2 this still works if no other pile is larger. The only difficulty is a move to C which changes the chosen two to a single. Leave the enlarged pile untouched and use another untouched two instead. If none exists, remove one additional single instead. In that case the old child was all singles and the new one has just one positive even pile, giving the same two-turn difference. See [Carry](lean/Carry.lean) and [Exchange](lean/Exchange.lean).

If the total outside a pile is ≤ 3k−1, the clipped totals at three and four are ≤ 3k+2 and ≤ 3k+3. This proves the single unrestricted shift. For two arbitrary piles and remaining total ≤ 2k, the clipped totals W and H are ≤ 2k+4 and ≤ 2k+6. This proves the two-pile version for k ≥ 5.

Now view the designated pile as a supply of counters. A turn on the other piles can be combined with one counter if it uses fewer than k piles. A turn spending just a counter is also allowed. [CapGame.equal](lean/CapGame.lean) proves that this is exactly the original game. Write d(n) for its length and B(n) for the preferred child length between d(n) and d(n+1), where even beats odd, a smaller even is preferred and a larger odd is preferred.

Use simultaneous induction on M to prove that B(n+2) = B(n)+2 and d(n+3) = d(n+1)+2 whenever n ≥ 2 is largest and M ≤ n+2k. At a tie for largest, or when n = 2, use the local calculation for both consecutive values. Indeed at a tie the total outside the two designated piles is at most 2k. At n = 2 the total outside the first is at most 2k+2. These give the clipped bounds for k ≥ 5. Other cases of the induction use the [transfer lemma](../pass-length/GRAPH.md) on the smaller boards. One can decrease n by one and still have a largest pile, and M decreases by at least one. Both required induction hypotheses follow. The second identity gives the length shift one step inside the stated window. The first, together with the fact that two consecutive d values cannot both be even, preserves the winner even on the boundary. See [Period](lean/Period.lean).

For n ≤ 1 only singles or empty piles remain. [Ones](lean/Ones.lean) handles these boards for k ≥ 5. The witnesses with 2k+2 singles have D = 4. Raising one to three gives D = 5. Repeating the shift proves the large-pile puzzle. To check its openings, shrink the distinguished pile in the child back to two or three and apply the losing table. The only possible losing child has a two and 2k singles.

### Small caps

* At k = 2, [Pair](lean/Pair.lean) translates the positive-pile encoding of [the earlier proof](../pass-length/) to ordinary lists including zeros, proving both directions of move equivalence and equality of lengths.
* At k = 3 and 4, normalize the other piles by deleting zeros and sorting, leaving two piles p and q apart. The finite rows are all partitions of mass at most 2k and one extra row of 2k+1 singles. These are 31 and 68 rows respectively. For each, [Cells](lean/Cells.lean) proposes 36 values with 0 ≤ p,q ≤ 5. [Bellman](lean/Bellman.lean) checks the recursion using kernel reduction. [Cover](lean/Cover.lean) checks coverage and closure. [Checked](lean/Checked.lean) proves every entry by induction on total size, using the move correspondence of [Finite](lean/Finite.lean) and symmetry in [Arrange](lean/Arrange.lean).
* For q ≥ 4, all children have their distinguished pile at least three. If their lengths shift by two, the same moves in the two games force the parent to shift by two. For q = 3 and p ≥ 6, interchange the piles and apply this step at p−2 with the other pile of size three or five. The child totals are strictly smaller than the starting total even in the latter application. Reduce p by two and finish by induction. This leaves just q = 3 and p ≤ 5 for the certificate. [Independent](lean/Independent.lean), [Edges](lean/Edges.lean) and [SmallCaps](lean/SmallCaps.lean) prove these steps and the small largest-pile cases. No finite cutoff is assumed for the original board.
