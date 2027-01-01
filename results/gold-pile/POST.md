# How much gold?

## Post

Six red counters. Two blue. You get to add a pile of gold counters, then I play first.

On a turn, either take 1 to 4 reds and blues combined (at most 2 reds), or take as many gold as you want, at least one.

Last counter wins. There's only one gold pile that beats me. How big?

![The puzzle](puzzle.png)

## Hint

Fill in the missing number. Each square is the losing gold count for that many reds and blues. Use the smallest number from zero up that you can't reach with a color move.

![Try the grid](grid.png)

## Answer

Eight. All eight smaller numbers are already in the green squares.

Less gold? I can move to the matching number. More gold? I can take the excess. With exactly eight, every move I make breaks the match.

![Why matching wins](answer.png)

## Bonus

Nine gold counters let me win no matter how many reds and blues you start with. Even a billion.

![A universal upper bound](theorem.png)

[Full formula, elementary grid and Lean proof](https://github.com/will-hamlin/math-discoveries/tree/main/results/gold-pile)
