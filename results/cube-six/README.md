# The winning shape in six-dimensional LinkStones

**The first player wins from any opening.** Something stronger holds.
After any legal first two turns, a third move wins exactly when it leaves
eight occupied vertices arranged like this.

* Pick a center.
* Include the center and all six neighbors.
* Add one vertex two steps from the center.

The center can be the opening stone or, in some cases, a stone just played
by the opponent. This is a computer-assisted proof, checked in Lean 4.

[Illustrated note](note.pdf) · [Proof](PROOF.md) · [Rules and goals](lean/Game.lean) ·
[Full classification](lean/Classification.lean) · [Literature check](STATUS.md)

## A puzzle with 32,767 legal moves

Imagine six switches. Each setting is a string of six zeros and ones. Two
settings are neighbors if flipping just one switch takes you from one to the
other. That gives 64 places to put stones.

Place the first stone anywhere. On each later turn, take any nonempty set
of unused places that already neighbor an occupied place. You cannot use
one of your new stones to reach another on the same turn. Whoever takes the
last place wins.

You open at `000000`. Your opponent takes all six strings with one 1.
The fifteen strings with two 1s are now available. You can take any
nonempty subset of them. Which moves win?

[![The puzzle and all fifteen available settings](puzzle.png)](puzzle.png)

<details>
<summary>Reveal the answer</summary>

**Take exactly one.** All fifteen single choices win. Every one of the
32,752 choices taking two or more loses. For example, take `110000` alone.
It touches `100000` and `010000`. That gives the winning shape centered
at `000000`.

Of the losing moves, 26,653 give the opponent a playable vertex that opens
nothing new. That is already enough for a forced win. The other 6,099
admit a reply to a position proved losing. The [proof](PROOF.md) explains
both arguments. [Puzzle.lean](lean/Puzzle.lean) proves that the fifteen
listed answers are distinct and exhaustive.

</details>

## What if the opponent takes fewer than six?

Always use this rule if you want one guaranteed winning move. **Fill the
remaining neighbors of your opening and take one two-switch setting
that was already available.** There is always one, since the opponent
took at least one neighbor. The eight occupied places then have the
winning shape with your opening at the center.

For example, if they take only `100000` and `001000`, play `010000`,
`000100`, `000010`, `000001` and `101000` together. The extra stone
`101000` touches both of theirs. Taking `010100` as the extra instead
would be illegal. Neither of its one-switch neighbors was occupied when
your turn began.

[![A winning position with the opening at the center](shape.png)](shape.png)

| Stones taken on turn two | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Wins centered on the opening | 5 | 9 | 12 | 14 | 15 | 15 |
| Wins centered on an opponent's stone | 5 | 2 | 0 | 0 | 0 | 0 |
| **All winning third moves** | **10** | **11** | **12** | **14** | **15** | **15** |

[Why only these shapes occur](PROOF.md#counting-the-winning-choices)

## The question

Hiromi Oginuma and Masato Shinoda introduce the [game](https://arxiv.org/pdf/2612.31793v1#page=2)
and give the winners for cubes of dimensions one through five in Theorem 11.
They leave [higher dimensions](https://arxiv.org/pdf/2612.31793v1#page=12)
for further work. This answers the next case. The authors made no prediction
for dimension six.

Will Hamlin with OpenAI Codex, 29 December 2026. The [search record](STATUS.md)
credits earlier partial results and describes its limits. No claim of
priority or independent peer review is made.

## Check it

Run these commands from this directory. Python 3.10 or newer is sufficient
for the first two. The third also needs the official Lean 4.33.1 toolchain
with `leanchecker`. No mathlib checkout is needed.

```sh
python -B verify.py
python -B -m unittest test_check
python -B replay.py --recheck --negative
```

The first command checks the [14 masks](positions.txt) proving the
first-player win, then the [16 additional masks](additional.txt) used for
the converse. It tests every legal third move for a representative of each
reply size. The tests compare optimized steps with direct computations on
the vertices.

The last command generates temporary reply data and builds the proof in
a fresh directory. It checks the printed axioms, rechecks the compiled
modules and deletes a required reply in a temporary copy to confirm that
the kernel rejects the damaged proof. The final statements are in
[Audit.lean](lean/Audit.lean). Use `--bin PATH` to specify a toolchain's
binary directory if needed.
