# Math discoveries

[Catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

Counterexamples and proofs by [Will Hamlin](https://github.com/will-hamlin) with OpenAI Codex. Each entry links to the original question, a written argument and the code needed to check it.

## Results

| # | Problem | Answer | Verification |
| ---: | :--- | :--- | :---: |
| 1 | [Must a most reliable edge addition maximize vertex connectivity?](results/vertex-reliability/) | No. On seven vertices the best score is 101/128. The only edge that raises connectivity scores 99/128. | [✅ Lean](lean/Discoveries/Seven.lean) |
| 2 | [Galvin–Marmorino, Question 6.3. Can we prescribe a balanced union of cliques?](results/induced-zykov/) | Proposed proof of **yes** for every feasible order, degree and independence bound. | [Proof](results/induced-zykov/PROOF.md) · [Lean lemmas](formal/) |

A check mark covers the main statement in the [catalogue](CONTENTS.md). Each entry identifies any further conclusions proved on paper. A formal proof establishes the encoded statement. Historical priority and external review are separate questions.

## Reproduce

Run `python -B verify.py` for the independent computations. Add `--lean` for the seven-vertex proof, which needs only the [pinned Lean toolchain](lean/lean-toolchain). The [separate project for Question 6.3](formal/) uses mathlib.

The layout takes inspiration from [Cinna Davis’s solved-conjectures collection](https://github.com/1337isnot1337/solved-conjectures).
