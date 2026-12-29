# Math discoveries

[Catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

Counterexamples and proofs by [Will Hamlin](https://github.com/will-hamlin) with OpenAI Codex and Claude. Each entry links to the original question, a written argument and the code needed to check it.

## Results

| # | Problem | Answer | Note | Verification |
| ---: | :--- | :--- | :---: | :---: |
| 1 | [Must a most reliable edge addition maximize vertex connectivity?](results/vertex-reliability/) | No. On seven vertices with ½ survival probability, the best addition succeeds in 101 of 128 cases. The only addition that raises connectivity succeeds in 99. | [PDF](results/vertex-reliability/note.pdf) | [✅ Lean](lean/Discoveries/Seven.lean) |
| 2 | [Galvin–Marmorino, Question 6.3. Can we prescribe a balanced union of cliques?](results/induced-zykov/) | Yes. Every feasible triple admits a regular graph inducing the requested union of cliques. | [PDF](results/induced-zykov/note.pdf) | [✅ Lean](formal/Zykov/Question.lean) |
| 3 | [Oginuma–Shinoda, §6. Who wins LinkStones on an 8 × 8 board?](results/linkstones/) | The first player. Exactly 32 of the 64 opening squares win, including all four corners. | [PDF](results/linkstones/note.pdf) | [✅ Lean](results/linkstones/lean/All.lean) |
| 4 | [Lyudogovskiy, Conjecture 6.1. What happens with any number of shapes?](results/staircases/) | The best arrangements keep a stable graph as they grow, and an exact formula counts the connections lost. The two-shape conjecture was [solved earlier by others](results/staircases/STATUS.md). | [PDF](results/staircases/note.pdf) | [✅ Lean](results/staircases/Many.lean) |
| 5 | [Archive entry 806941. Is λ₂ at most the Randić index minus log radius?](results/bridge-radius/) | No. Join two copies of a 29-vertex clique, each missing one edge. The bound fails for this graph and for every larger clique size. | [Proof](results/bridge-radius/PROOF.md) | [✅ Lean](formal/Cazenave/BridgeAnswer.lean) |
| 6 | [Cazenave, Table 1, rows 1, 10, 11 and 22. Do these Randić index bounds hold?](results/cazenave-table/) | Three hold and row 10 fails. All four were [settled earlier by Wangchaohong Ke](results/cazenave-table/README.md#prior-work). This entry gives complete Lean proofs, with an exact infimum for row 10. | [Notes](results/cazenave-table/README.md) | [✅ Lean](formal/Cazenave.lean) |
| 7 | [Archive entries 481680, 477903, 501180 and 2322190. Do adjacency rank and the largest eigenvalue control the Randić index?](results/randic-rank/) | No. All four proposed bounds fail, the first two on a graph of 602 vertices. The corrected bounds have optimal constants and exact equality cases. | [Proof](results/randic-rank/PROOF.md) | [✅ Lean](results/randic-rank/#check-it) |
| 8 | [Oginuma–Shinoda, §6. Who wins LinkStones on the six-dimensional cube?](results/cube-six/) | The first player. Every winning third move makes the same eight-stone shape. In the [puzzle](results/cube-six/puzzle.png), exactly 15 of 32,767 moves win. | [PDF](results/cube-six/note.pdf) | [✅ Lean](results/cube-six/lean/Classification.lean) |
| 9 | [Oginuma–Shinoda, §6. Who wins LinkStones on four rows?](results/four-rows/) | The first player wins from width three. [All openings](results/four-rows/openings.png) repeat in blocks of five. One more column can multiply the winning starts by eight. | [PDF](results/four-rows/openings.pdf) | [✅ Lean](results/four-rows/lean/Audit.lean) |
| 10 | [Oginuma–Shinoda, §6. Can the tree pairing theorem extend to other graphs?](results/clique-tree/) | Yes. A [unique pairing test](results/clique-tree/PROOF.md) works for a tree of rooms of any fixed size. [Move one door](results/clique-tree/door.png) and the winner changes. | [PDF](results/clique-tree/note.pdf) | [✅ Lean](results/clique-tree/lean/Audit.lean) |
| 11 | [Can adding links change the winner three times?](results/columns/) | Yes. On a [4 × 8 board](results/columns/puzzle.png), the number of winning openings goes 4 → 0 → 12 → 0. The three changes flip the winner at six widths in every 35. | [PDF](results/columns/note.pdf) | [✅ Lean](results/columns/lean/Flips.lean) |
| 12 | [Do the winners repeat on a ring of rooms?](results/rings/) | Yes, from one room on. Every period ends with Player 1, Player 2, Player 2. The [shortest period at 23 seats](results/rings/billion.png) is 1,048,019,148 by two computations. | [PDF](results/rings/note.pdf) | [✅ Lean, general theorem and periods through 10](results/rings/lean/Audit.lean) |
| 13 | [Which openings win on three circular rows?](results/circular/) | [All 27, none, all 33](results/circular/openings.png) at 9, 10 and 11 columns. From 20 columns on, the remainder after division by three gives every winning opening. | [PDF](results/circular/note.pdf) | [✅ Lean](results/circular/lean/Audit.lean) |
| 14 | [Who wins on a star with one long tail?](results/star-kayles/) | Only six short spokes give infinitely many losses. At [58 edges](results/star-kayles/puzzle.png), exactly 15 of 241 moves win. The full value has least eventual period 48 at 76 spokes. | [PDF](results/star-kayles/note.pdf) | [✅ Lean, outcomes and fixed values](results/star-kayles/lean/Audit.lean) |

A check mark covers the main statement in the [catalogue](CONTENTS.md). Each entry identifies any further conclusions proved on paper. A formal proof establishes the encoded statement. Historical priority and external review are separate questions.

## Reproduce

Run `python -B verify.py` for the independent computations. Add `--lean` for the seven-vertex proof, which needs only the [pinned Lean toolchain](lean/lean-toolchain). Add `--zykov` for Question 6.3 after [setting up mathlib](formal/). Use `--linkstones` for the 8 × 8 game, `--cube-six` for the six-dimensional cube, `--four-rows` for every board with four rows, `--clique-tree` for the room pairing theorem, `--columns` for twelve column shapes, `--rings` for the ring theorems, `--circular` for three circular rows or `--star-kayles` for stars with a growing path. These require Lean without mathlib. Add `--staircases` for the shape theorems or `--cazenave` for the Randić index theorems, which need mathlib.

The layout takes inspiration from [Cinna Davis’s solved-conjectures collection](https://github.com/1337isnot1337/solved-conjectures).
