# One more pile

## Post

A game takes 2,000 turns. I add one pile of two counters. Now it takes **four**.

I add one more identical pile. Now it takes **2,002**.

Same rules. Same winner. Can you see why?

![Puzzle](puzzle.png)

## Reveal

Start with 1,000 piles of two. Take one counter from each of 1 to 1,000 piles per turn. Last move wins. The winner plays fast and the loser stalls.

With 1,001 piles the trick is to take from every pile your opponent missed. After two turns every pile has exactly one left. Your opponent can’t take them all. You can finish on turn four.

![Three answers](answer.png)

![The four-turn strategy](strategy.png)

![Why one more pile changes the length again](proof.png)

## Follow-up

The same thing happens for any limit k ≥ 2. With k, k+1 and k+2 piles of two, the game lasts 2k, 4 and 2k+2 turns. The second player wins every time.

[Earlier results](https://github.com/will-hamlin/math-discoveries/blob/main/docs/counter-games-priority.md#43-more-piles) give the winners and the four-turn case. The length formula goes further, covering every board with at most 3k+2 counters.

[Short argument, general proof and Lean verification](https://github.com/will-hamlin/math-discoveries/tree/main/results/more-piles)
