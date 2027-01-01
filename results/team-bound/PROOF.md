# Two failures at 16 and an unbounded family

Use the [uniform game rules](../winner-thresholds/PROOF.md). Number players and teams from one. There are $t$ teams, each occupying $d=t-c$ consecutive places, starting with Team 1 in places 1 through $d$. Turns repeat cyclically. The team of the last mover wins.

The formal model [Team.lean](lean/Team.lean) numbers turns and teams from zero. It credits the previous mover at a terminal node. It requires a winning choice on each team turn and covers every possible move on every opposing turn.

## No choices

Take $c=4$, $t=6$, $d=2$, $n=16$ and any $k\ge1$. These parameters satisfy $t=c+2$ and $n=2d^2+4d$. The only way to move is to replace five units with a five. After three such moves, the board contains one unit and three fives. A combine using the fives needs at least four of them, and a split needs five. This is terminal. Player 3 belongs to Team 2.

## Choices for both sides

Take $c=2$, $t=4$, $d=2$, $n=16$, and $k\ge2$. Again both bounds hold with equality. The denominations in play are 1, 3 and 9. Use coordinates counting these tokens.

The first two turns are forced, leaving $(10,2,0)$. Player 3 can combine to $(7,0,1)$ or make another three to reach $(7,3,0)$. From the former, Player 4 must make a three. From the latter, Player 4 can make a three, combine, or split three threes into a nine.

This leaves exactly the three boards below. Players 5 and 6 form Team 3.

| Board after four moves | Team 3's policy | Last turn |
|---|---|---:|
| $(4,1,1)$ | Make one three | 5 |
| $(4,4,0)$ | Combine three units and two threes into a nine | 5 |
| $(7,0,1)$ | Make a three on each turn | 6 |

Every row ends at $(1,2,1)$. There are too few units to make a three or to combine with the threes. The nine cannot move. Thus Team 3 wins regardless of Team 2's decisions. [Choices.lean](lean/Choices.lean) checks all the replies for every $k\ge2$.

## Why a bound depending only on team size cannot work

Fix **any** $d\ge2$ and **any** $k\ge1$. Choose

$$
 c\ge 2d+3,\qquad t=c+d,\qquad n=d(c+1)\ge2d^2+4d.
$$

There are $d$ compulsory moves, each replacing $c+1$ units by one token in the next box. The resulting $d$ tokens fall short of the $c$ needed for any combine involving that box. Splitting takes $c+1$. Thus Player $d$ of Team 1 makes the last move.

At $c=2d+3$ the printed bound is attained exactly. Increasing $c$ gives arbitrarily large failures with the same $d,k$. This rules out every finite replacement depending only on $d$, even with $k$ fixed. It leaves room for bounds depending on $c$ as well. See [Examples.lean](lean/Examples.lean).
