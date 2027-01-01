# The last false start

## Post

I put x red counters and x + 1,000,000 blue counters on a table.

We take turns removing one red and two blue. If you can't, you lose.

Write down who wins for x = 0, 1, 2, …

L W L W L W L W …

At what x does a block start repeating **forever**? You can choose any block length.

![Puzzle card](puzzle.png)

## Reveal

**999,999.** The repeating block is W L L W.

The trick is to count turns. First the reds run out. Once x reaches a million, it takes two more blues to buy another turn. So the wins and losses start arriving in pairs.

![Try eight extra blues](answer.png)

## Why a longer block can't help

From a million onward, the start of a losing pair comes every four spots. Any period has to be a multiple of four.

At 999,998 you lose. Jump forward by **any** positive multiple of four and you win. At 999,999 you already fit the repeating pattern.

![Last mismatch](proof.png)

## Connection to the paper

[Larsson, Saha and Yokoo asked](https://arxiv.org/pdf/2307.12458v4#page=30) whether a game that settles into a pattern along every rational line has uniform bounds. This game gives a no. Just change the number of extra blues and you can delay the switch as long as you want.

![A family of parallel lines](theorem.png)

Their Lemma 18 describes the one-move game. The trick is to see exactly how late the pattern can start. [Another route uses Chakrawar’s earlier three-move theorem.](https://github.com/will-hamlin/math-discoveries/blob/main/results/diagonal-period/RELATED.md)

[Full argument and Lean proof](https://github.com/will-hamlin/math-discoveries/tree/main/results/diagonal-period)
