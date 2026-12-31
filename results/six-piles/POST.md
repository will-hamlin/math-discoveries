# Post draft

## Puzzle

Six piles. Take one counter from each of three different nonempty piles per turn. Last move wins.

1 · 8 · 8 · 10 · 10 · 13

Only two of the 20 opening choices win. Can you find both?

Bonus question. Add two to each of the three biggest piles. Would you change your move?

## Reveal

Take both tens and either eight. Leave the 13 alone.

Add two to each of the three biggest piles a million times and the exact same two choices still win. Go back one step to 1, 8, 8, 8, 8, 11 and every opening loses.

## The result

In 2021, Chikin and coauthors conjectured that when the total leaves 0 or 1 after division by three, adding two to each of the largest three piles never changes who wins.

I worked with OpenAI Codex to prove both cases in Lean and classify every sorted addition that works. The authors knew a counterexample when the remainder is 2. We proved theirs is the smallest.

[Original paper, p. 7](https://math.colgate.edu/~integers/vg4/vg4.pdf#page=7) · [Proof and playable puzzle](https://github.com/will-hamlin/math-discoveries/tree/main/results/six-piles)

## Image descriptions

1. [Puzzle](puzzle.png). The six labelled piles A through F have 1, 8, 8, 10, 10 and 13 counters. Select three distinct piles. Only two choices win.
2. [Answer](answer.png). Take one from D and E and one from either B or C. The sorted pile sizes left for your opponent are 1, 7, 8, 9, 9, 13.
3. [Twist](twist.png). Starting at 1, 8, 8, 8, 8, 11 the second player wins. Adding two to each of the biggest three switches the win to the first player. The same two openings win after every further addition.
4. [Theorem](theorem.png). When the total leaves zero or one on division by three the winner never changes under this addition. When it leaves two the winner can change.
