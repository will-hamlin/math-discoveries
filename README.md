# Math discoveries

[Catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

Counterexamples and proofs by [Will Hamlin](https://github.com/will-hamlin) with OpenAI Codex. Each entry links to the original question, a written argument and the code needed to check it.

## Results

| # | Problem | Answer | Note | Verification |
| ---: | :--- | :--- | :---: | :---: |
| 1 | [Must a most reliable edge addition maximize vertex connectivity?](results/vertex-reliability/) | No. On seven vertices with ½ survival probability, the best addition succeeds in 101 of 128 cases. The only addition that raises connectivity succeeds in 99. | [PDF](results/vertex-reliability/note.pdf) | [✅ Lean](lean/Discoveries/Seven.lean) |
| 2 | [Galvin–Marmorino, Question 6.3. Can we prescribe a balanced union of cliques?](results/induced-zykov/) | Yes. Every feasible triple admits a regular graph inducing the requested union of cliques. | [PDF](results/induced-zykov/note.pdf) | [✅ Lean](formal/Zykov/Question.lean) |
| 3 | [Oginuma–Shinoda, §6. Who wins LinkStones on an 8 × 8 board?](results/linkstones/) | The first player. Exactly 32 of the 64 opening squares win, including all four corners. | [PDF](results/linkstones/note.pdf) | [✅ Lean](results/linkstones/lean/All.lean) |
| 4 | [Lyudogovskiy, Conjecture 6.1. What happens with any number of shapes?](results/staircases/) | The best arrangements keep a stable graph as they grow, and an exact formula counts the connections lost. The two-shape conjecture was [solved earlier by others](results/staircases/STATUS.md). | [PDF](results/staircases/note.pdf) | [✅ Lean](results/staircases/Many.lean) |

A check mark covers the main statement in the [catalogue](CONTENTS.md). Each entry identifies any further conclusions proved on paper. A formal proof establishes the encoded statement. Historical priority and external review are separate questions.

## Reproduce

Run `python -B verify.py` for the independent computations. Add `--lean` for the seven-vertex proof, which needs only the [pinned Lean toolchain](lean/lean-toolchain). Add `--zykov` for Question 6.3 after [setting up mathlib](formal/). Add `--linkstones` for the 8 × 8 game, which needs only Lean, and `--staircases` for the shape theorems, which need mathlib.

The layout takes inspiration from [Cinna Davis’s solved-conjectures collection](https://github.com/1337isnot1337/solved-conjectures).
