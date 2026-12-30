# One more counter

## Post

Three piles of 3, 4 and 6 counters. A bank of 6 coins.

Pick any piles and take one from each, or take one or more bank coins. Last move wins.

One opening wins. Add a counter to the last pile and every move loses. Add another and one wins again.

Which moves?

## Answer

With 3, 4, 6 take five bank coins. With 3, 4, 7 the second player wins. With 3, 4, 8 take one counter from the last pile. The trick is that the three piles together are worth 1, then 6, then 7. Leave both sides equal and your opponent has to break the tie.

## The bigger pattern

Choose any odd number for the first pile and a larger even number for the second. Start the third pile one below their sum. Add one, then one more. The answers are always the same, even for piles with a hundred digits.

## The proof

We found a formula covering every three-pile position. Five ways to shrink the piles preserve the calculation, so only 3,654 small cases need checking. Lean verified the reductions, those cases and the winning moves for every pile size.

## Credit and scope

This is [slow Moore Nim](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7) with all three piles playable on the same turn, plus a separate ordinary Nim pile. The bank can be played only by itself. The paper treats the two-pile cap and the zero test. The three-board challenge is our own. No claim of publication priority.

## Image descriptions

1. Three stacks with 3, 4 and 6 blue counters. Two dotted spaces above the third stack show the next two versions. Six gold coins sit separately. Take one from each selected pile or take coins from the bank. Last move wins.
2. With 3, 4 and 6, remove five coins. With 3, 4 and 7, every opening loses. With 3, 4 and 8, take one from the last pile. These are the only winning moves.
3. The seven choices of piles leave scores 0, 5, 3, 5, 3, 4, 2 on the first board. They leave 1, 4, 2, 1, 0, 5, 3 on the second and 0, 5, 3, 6, 1, 4, 2 on the third. The first missing numbers are 1, 6 and 7.
4. For any smaller odd pile and larger even pile, move the third from one below their sum to one above it. The value goes from 1 to 6 to 7. A score of seven occurs exactly when the smallest pile is odd, both others are even and the largest exceeds the other two combined.
