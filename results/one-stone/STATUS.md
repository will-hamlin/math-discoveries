# Sources and scope

Checked 31 December 2026.

[Beideman, Bowen and Müyesser, *The Sprague–Grundy function for some selective compound games*, INTEGERS 20 (2020), G4, p. 20, Question 5](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=20) ask which sequences of games have periodic values when put in selective compound with any fixed Nim heap. The discussion already notes that ordinary periodicity alone is insufficient. Their Theorem 6 treats finite subtraction sets by a finite-memory argument.

We use eventual periodicity, as in the paper's examples. The period may depend on the fixed heap size. We include the unaugmented case $k=0$. If ordinary periodicity is assumed, this gives the same class as requiring the tests for all positive sizes. All hardness examples in [the reduction](COMPUTABILITY.md) already have periodic ordinary values. The games here are normal-play impartial games of finite depth, with no common bound on depth across the sequence.

The [criterion](PROOF.md) is exact but can involve infinitely many finite-alphabet sequences. It supplies a classification on the original graphs and a finite test per round on a single finite graph. Testing the entire property of a sequence specified by a program is undecidable even under the restrictions in the reduction. The all-heaps question differs from [Question 2](../many-heaps/) about increasing one ordinary Nim pile and from [the Star Kayles conjecture](../star-kayles/).

We checked the article, preprint and later references using the authors, question number, “selective compound”, “periodicity”, “binary”, “depth”, “forced moves” and “decidability” in papers, public code and indexed discussion. The [known result about a growing auxiliary heap](https://github.com/aliromman/math/tree/8788c03370e826d85caef6c0b6cb485924351faf/conjectures/SelectiveCompound) treats Question 3. We did not locate this classification or threshold example. No priority or independent review is claimed.

[Kernel selection](lean/Kernels.lean), [the binary formula](lean/Binary.lean), [failure of every finite test](lean/Sparse.lean) and [the unbounded example](lean/Three.lean) are checked from the move rules in Lean. [The replay script](replay.py) copies the common model from [Many.lean](../many-heaps/lean/Many.lean) and its dependencies in [auxiliary-nim](../auxiliary-nim/). The Python check covers all graphs on at most six vertices whose edges go to smaller numbers, including all possible choices of the root. It compares heap sizes 0 through 4 with direct mex.

Developed with OpenAI Codex.
