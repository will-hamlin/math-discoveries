# Cross out 80 moves

## Post

Take 1 to 10 red counters AND 1 to 9 blue counters every turn. If you can't take both colors, you lose.

There are 90 possible moves. I can cross out 80 of them for both players without changing who wins, no matter how many counters we start with.

Which 10 would you keep?

![The 90 possible moves](puzzle.png)

## Reveal

Keep the nine equal moves, one of each through nine of each. Add just one more, ten red and nine blue.

![Ten moves suffice](answer.png)

## The trick

On paper, cancel as many groups of 11 red and 10 blue as you can. A zero remainder in either color means you lose.

If both are positive, pick the smallest remainder that fits its color's limit. Take that many of each, stopping at nine blue. You just handed over a zero.

![The strategy](strategy.png)

## Bonus

Ten is the minimum. With ten blues and one to ten reds, the only way to leave a losing board is to take every red. That requires ten different red amounts.

There are exactly **45** ways to choose the ten moves. Can you see why?

![Why nine moves cannot work](proof.png)

[Smith's 1966 rule](https://github.com/will-hamlin/math-discoveries/blob/main/docs/counter-games-priority.md#54-minimum-move-lists) gives the winner with all 90 moves. The puzzle asks how many moves we can erase.

[The count, the general proof and Lean verification](https://github.com/will-hamlin/math-discoveries/tree/main/results/all-piles)
