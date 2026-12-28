# Math discoveries

[Catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

Counterexamples and proofs by [Will Hamlin](https://github.com/will-hamlin) with OpenAI Codex. Each entry links to the original question, a written argument and the code needed to check it.

## Results

| # | Problem | Answer | Lean |
| ---: | :--- | :--- | :---: |
| 1 | [Must a most reliable edge addition maximize vertex connectivity?](results/vertex-reliability/) | No. On seven vertices the best score is 101/128. The only edge that raises connectivity scores 99/128. | [✅](lean/Discoveries/Seven.lean) |

A check mark covers the main statement in the [catalogue](CONTENTS.md). Each entry identifies any further conclusions proved on paper. A formal proof establishes the encoded statement. Historical priority and external review are separate questions.

## Reproduce

Run `python -B verify.py` for the independent computations. Add `--lean` to run the formal proofs with the [pinned Lean toolchain](lean/lean-toolchain). The checks use only the Python and Lean standard libraries.

The layout takes inspiration from [Cinna Davis’s solved-conjectures collection](https://github.com/1337isnot1337/solved-conjectures).
