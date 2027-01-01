# The 2,027-counter game

## Post

A New Year's Eve puzzle. I put 2,027 counters on a table.

🔴 1,002 red

🔵 1,025 blue

Take turns taking 1 to 4 counters. At most two can be red. Last counter wins.

You go first. There are 11 opening moves and only **one** wins. What do you take?

![The 2,027-counter game](puzzle.png)

## Reveal

Take two of each.

Count every red as three points and every blue as one. There are 4,031 points. Your opening takes eight, leaving exactly 9 × 447.

Whatever your opponent does, make their turn and yours total nine points. You win on turn **895**.

![The only winning opening](answer.png)

## How to reply

With n pairs left, keep at least 2n reds. The blues always come in multiples of three at the start of a pair. That makes every reply in this table possible.

![Three ways to make nine](strategy.png)

## Twist

Repaint just four reds blue. You still have 2,027 counters. Now **every** opening loses.

The repaint already took eight points off the board. The second player gets to use the strategy from the start.

![Why a repaint changes the winner](twist.png)

[Elementary proof and the theorem for any number of colors](https://github.com/will-hamlin/math-discoveries/tree/main/results/nested-colors)
