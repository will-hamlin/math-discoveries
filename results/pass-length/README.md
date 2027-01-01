# Five ones and a mountain

Start with five piles of one and a pile of 1,000,001. Each turn, remove one counter from each of one or two different nonempty piles. Last move wins. The winner tries to win quickly and the losing player tries to delay defeat.

**How many turns take two counters?** Exactly **three**. There are 1,000,006 counters and 1,000,003 turns. The only winning opening is to take one from the large pile and one from any singleton.

[Puzzle](puzzle.png) · [Answer](answer.png) · [Shortcut](shortcut.png) · [Theorem](theorem.png) · [PDF](note.pdf) · [Post](POST.md)

## The result

For **any number of piles**, let $n$ be the size of a largest pile and $M$ the sum of the others. If $n\ge M-3$, adding two counters to that pile adds exactly two turns of optimal play. It leaves both the winner and the number of two-counter moves unchanged. The constant is sharp. Six ones take four turns, but increasing one pile to three gives five turns and reverses the winner.

The [million-turn example also follows](../../docs/counter-games-priority.md#37-a-large-pile) from Sánchez Galán and Xu, Corollary 8.6. Their formula covers any number of singletons and one other pile after the largest-pile reduction. The threshold above allows the other piles to have arbitrary sizes.

This extends the [earlier six-pile outcome bound](../seven-piles/) to exact optimal lengths and arbitrary pile counts. It gives a reduction for the large-pile range of the Moore game mentioned in [Sánchez Galán and Xu, §9](https://arxiv.org/pdf/2611.27343#page=17). The length for a general board with no large pile remains a separate question. The [status review](STATUS.md) records the literature checked.

A [more general theorem](GRAPH.md) works for any game graph with a decreasing integer rank. Give players a shared counter. They can spend one unit alone or with a move from a specified subset. If at most $h$ graph moves remain, the winner repeats with period two from $h-1$ units onward, and the optimal length increases by two from $h$ units onward. We give examples showing that both bounds are sharp for every $h\ge4$.

[Proof for piles](PROOF.md) · [General proof](GRAPH.md) · [Game rules and target](lean/Nim.lean) · [Main theorem](lean/Sharp.lean) · [Formal audit](lean/Audit.lean)

## Reproduce

From this directory run

~~~sh
python -B verify.py
python -B replay.py --recheck --negative
~~~

The Python check uses only the standard library. It recomputes every entry in the 1,428-position Lean table from the ordinary pile rules. It also checks 7,839 eligible partitions through 31 counters, all 729 assignments of edge types to four ordered vertices, and the two sharpness families through height 80.

The formal replay uses Lean 4.33.1 and Std. It rebuilds the game recursion from [Clock](../shortest-play/lean/Clock.lean) and its [import](../seven-piles/lean/Goal.lean), verifies the statement digests and all local modules, replays with the kernel checker and tests an intentionally false game length. To point at a particular Lean installation use the replay script’s `--bin` option.

Will Hamlin with OpenAI Codex · 31 December 2026
