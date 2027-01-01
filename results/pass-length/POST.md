# First post

Five piles of one counter. One pile of 1,000,001.

Each turn, take one counter from each of one or two different piles. Last move wins.

The winner wants to finish fast. The loser wants to stall.

On how many turns will someone take TWO counters?

[Puzzle](puzzle.png)

## First reply

Just three.

There are 1,000,006 counters and the game lasts 1,000,003 turns. Every turn removes one counter. Three have to remove an extra one.

The only winning opening is to take one from the big pile and one from any of the five little piles.

[Answer](answer.png)

## Second reply

Shrink the big pile to 3. The game now takes 5 turns.

Put the 499,999 pairs back. Each pair adds exactly 2 turns.

This works with any number of piles once the largest pile holds at least the total of the others minus 3.

[Shortcut](shortcut.png) · [Theorem](theorem.png)

## Follow-up

Why minus 3? Six piles of one take four turns. Change one pile to three and the game takes five turns. The winner flips.

The puzzle’s length also follows from [Sánchez Galán and Xu, Corollary 8.6](https://arxiv.org/html/2611.27343v1). We proved the sharp bound in Lean for any number of piles, whatever sizes the smaller piles have.

[Proof and verification](https://github.com/will-hamlin/math-discoveries/tree/main/results/pass-length)

## Alt text

Five single blue counters and an orange stack labeled 1,000,001. Take from either one or two different piles. The puzzle asks how many turns take two counters if the winner speeds up play and the loser delays it.
