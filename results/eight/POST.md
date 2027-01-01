# Eight cards, 480 turns

**Post 1** · Attach [the puzzle](puzzle.png).

A rule repeats every 8 turns. A published formula says the pattern it makes should repeat within 336 turns. This one takes 480.

It starts 8, 12, 11, 0, 1, 2, 3, 4, 5, 6, 7, 18…

Can you see why the first three numbers matter?

**Post 2** · Attach [the clocks](clocks.png).

Normally you write the turn number minus 3. But turn 0 already took 8, so what happens on turn 11?

You write 18 instead. Now turn 21 has a problem.

Follow all three chains. They return to the same cards after 32, 24 and 40 turns.

**Post 3** · Attach [the answer](answer.png).

The first common return is 480. Each clock has a telltale move, so even if you ignore an arbitrarily long beginning, you can’t get a shorter repeat.

**Post 4**

Jin Xu had already spotted rotation exceptions to the 2021 bound. This example shows a second issue. The formula requires cycle lengths adding up to exactly 13. The winning combination is 3, 4 and 5. It leaves a slot unused.

We proved the corrected maximum in Lean, including examples that reach it for every pair of bounds.

[Proof, code and sources](https://github.com/will-hamlin/math-discoveries/tree/main/results/eight)
