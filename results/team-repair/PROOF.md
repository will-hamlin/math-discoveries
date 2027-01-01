# A shortcut of exactly one team

Use the [uniform game](../winner-thresholds/PROOF.md), with $b=c+1$. Let $x$ count units and $y$ count tokens of value $b$. A team's winning strategy must succeed against every combination of opposing choices.

## A contradiction that survives later changes of strategy

Suppose the same board occurs twice, with the second start $d$ turns later in the seating cycle. Our chosen team, which owns $d$ consecutive seats out of $td$, never controls the same future turn in both games.

It cannot force a win in both. Couple the games move by move. Whenever the team controls one game, play its prescribed move in both. When it controls neither, make the same arbitrary move in both. The boards stay identical until termination, but the team cannot own both last moves. This argument works even when the guaranteed strategies depend on the histories. [Apart.lean](lean/Apart.lean) formalizes it.

## Two routes to the same board

Assume $m\ge d$, $x\ge mb$, $y+m\ge db$. Write exponents for repetition. The two routes

$$
 S_0^m S_1^d,\qquad S_0^{m-d} C_1^d
$$

have respective lengths $m+d$ and $m$. Each $C_1$ consumes $c$ tokens from the second box and at most $b$ units. After $m-d$ unit moves, at least $dc$ tokens and $db$ units remain, so both routes are legal. Since the net effect of $C_1$ equals that of $S_0$ followed by $S_1$, they end at identical boards. This includes $k=1$, when $S_1$ gives a unit back.

If the next $m+d$ moves all belong to opponents, both routes must preserve an alleged forced win. This contradicts the coupling. See [Repeats.lean](lean/Repeats.lean) and [Exchange.lean](lean/Exchange.lean).

## At least $c+3$ teams

There are at least $(b+1)d$ consecutive opposing turns in each circuit. We can get to the start of such a stretch within $(b+1)d$ moves. Indeed, if the target's first block starts at least that late we use the opening itself. Otherwise we start just after that block, whose beginning is a multiple of $d$.

Take $m=db$. The two routes now fit even with an empty second box. Each earlier move uses at most $b$ units. Thus $((b+1)d+db)b=db(2b+1)$ initial units suffice. A strategy guaranteeing a win must give some continuation through the opening, since a unit move remains affordable at every required step.

## Exactly $c+2$ teams

Here a circuit lasts $L=(b+1)d$ turns and the opposing stretch has length only $bd$. Start just after the target team's first block, within $L$ moves.

If $y\ge d$, take $m=dc$. Then $m+d=db$ and the routes fit. Otherwise have the opponents play $db$ unit moves. Follow the putative winning strategy for the team's next $d$ moves. Every move removes at most $b$ tokens from the second box, with equality **only** for $S_1$. Consequently the new $y$ is at least the old one.

Equality would require all $d$ team moves to be $S_1$. That gives the long route for $m=db$. The short route for this same $m$ takes only $db$ opposing turns, so it must also preserve a guaranteed win. The two routes contradict the coupling again.

Thus $y$ increases by at least one every circuit under the alleged strategy. At most $d$ circuits suffice to bring $y$ to at least $d$. We budget $L$ moves to reach the first opposing stretch, $dL$ moves for growth, and $dc$ unit moves for the last pair of routes. Allowing $b$ units per move gives

$$
 b(L+dL+dc)=db((d+2)b+d).
$$

[Follow.lean](lean/Follow.lean) proves the resource bounds, [Growth.lean](lean/Growth.lean) proves strict growth and [Bounds.lean](lean/Bounds.lean) handles the two schedules. [Corrected.lean](lean/Corrected.lean) states the general and specialized results.
