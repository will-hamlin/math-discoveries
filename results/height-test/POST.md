# The 121-board trap

## Post

Every turn, take 1 to 9 red counters and the same number of blue. Or take exactly 10 red and 9 blue. Last move wins.

I checked every board with 0 to 10 of each color. All 121 times, swapping colors kept the winner the same.

Who wins with 10 red and 11 blue? What about 11 red and 10 blue?

![Two almost identical games](puzzle.png)

## Reveal

With ten reds you can take 10 red and 9 blue to win on the spot.

With eleven reds that leaves a pair. Any equal move leaves one to nine blues and an extra red. Your opponent can always take all the blues with matching reds and win.

![The answer](answer.png)

## Why this matters

All 121 boards fit a simple prediction. You lose exactly when the smaller pile is a multiple of eleven. It first breaks one step outside the square.

![The trap](grid.png)

Here’s what surprised me. For **any** fixed list of moves taking at most ten of either color, if this prediction gets all 144 boards through eleven right, it works forever.

![The theorem](theorem.png)

[Full theorem and Lean proof](https://github.com/will-hamlin/math-discoveries/tree/main/results/height-test)
