# Math discoveries

[Catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

Counterexamples and proofs by [Will Hamlin](https://github.com/will-hamlin) with OpenAI Codex. Each entry links to the original question, a written argument and the code needed to check it.

## Results

| # | Problem | Answer | Note | Verification |
| ---: | :--- | :--- | :---: | :---: |
| 1 | [Must a most reliable edge addition maximize vertex connectivity?](results/vertex-reliability/) | No. On seven vertices with ½ survival probability, the best addition succeeds in 101 of 128 cases. The only addition that raises connectivity succeeds in 99. | [PDF](results/vertex-reliability/note.pdf) | [✅ Lean](lean/Discoveries/Seven.lean) |
| 2 | [Galvin–Marmorino, Question 6.3. Can we prescribe a balanced union of cliques?](results/induced-zykov/) | Yes. Every feasible triple admits a regular graph inducing the requested union of cliques. | [PDF](results/induced-zykov/note.pdf) | [✅ Lean](formal/Zykov/Question.lean) |

A check mark covers the main statement in the [catalogue](CONTENTS.md). Each entry identifies any further conclusions proved on paper. A formal proof establishes the encoded statement. Historical priority and external review are separate questions.

## Reproduce

Run `python -B verify.py` for the independent computations. Add `--lean` for the seven-vertex proof, which needs only the [pinned Lean toolchain](lean/lean-toolchain). Add `--zykov` for Question 6.3 after [setting up mathlib](formal/).

The layout takes inspiration from [Cinna Davis’s solved-conjectures collection](https://github.com/1337isnot1337/solved-conjectures).
