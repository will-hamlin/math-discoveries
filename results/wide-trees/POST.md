# A million coins

## Post

Seven coins. Sixteen dots. One winning move.

Take one or more coins, or mark one dot to start the tree. Later tree moves mark any nonempty set of blank dots next to old marks. Last move wins.

Which dot wins with seven coins? And with six?

## Answer

Seven picks M. Six picks F. The number at each dot is the pile that balances what remains if you start there. A move breaks a tie. The other player can always restore it. Each of those two numbers occurs just once.

## The bigger question

How many neighbors per dot would it take to make a million coins a losing start? Exactly 20. With 19 neighbors you get at most 524,287 choices after a first mark. The hard part was making one tree offer every smaller score and miss a million.

## A second surprise

One tree with at most 20 neighbors per dot has a different, unique winning first move for each pile from 786,432 to 1,048,575. All 262,144 answers live on the same tree. That one balances 1,048,576 coins. The tree that balances a million is a separate construction.

## Source and scope

The tree game is [LinkStones by Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=12). The 16-dot example comes from our earlier degree-three work. The new argument treats every degree limit from three upward. This is an existence proof. We did not draw the million-coin tree. No priority claim.

## Image descriptions

1. Seven gold coins above a tree labeled A through P. Its edges are AB, AF, AK, BC, CD, CE, FG, FH, HI, IJ, KL, LM, MN, MO and OP. The player can take one or more coins or play one tree turn. Mark one dot on the first tree turn. Later mark any nonempty subset of the blank neighbors of old marks. The last move wins.
2. The same tree shows the scores in alphabetical order. They are 5, 1, 4, 0, 0, 6, 0, 0, 2, 0, 3, 2, 7, 1, 1, 1. Only M gives 7 and only F gives 6. The first missing score is 8.
3. A million is between 524,288 and 1,048,576. A tree requires a maximum degree of at least 20 to balance a million coins. Twenty is sufficient.
4. A schematic path from a selected center to a junction goes through gates numbered 3, 2, 1 and 0. Each protects a range of scores. Lengths are schematic.
