# Sources and scope

**Checked 31 December 2026.** This entry concerns two questions.

* Kadam, Dufour and Heubach, [The Invariance Reduction Process, Open Problem 3, p. 29](https://arxiv.org/pdf/2604.02587v1#page=29), ask for the solution of SetNim on four piles with maximal move sets $AB,BC,D$. We order the path as left, middle, right and use lower-case $(b,a,c,d)$ to keep the middle pile first in the Auxiliary Nim notation $G(a,b,c)$. The [proof](PROOF.md) gives a loss test at every position and the full set of winning moves. It handles the stated subgame. The larger six-pile circular game remains separate.
* Beideman, Bowen and Müyesser, [The Sprague–Grundy function for some selective compound games, Section 3.1, Question 1](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=18), ask for a nonrecursive description of the three-pile value. Section 3 of the proof gives one as a finite matrix power. Its dimension depends only on the smaller end. It can be much larger than the orbit that the solver visits. This leaves room for simpler arithmetic formulas and faster algorithms in the two-large-ends regime.

## Prior results

The reduction to equality of a three-pile value and a fourth independent pile is standard Sprague–Grundy theory. The earlier [mixed-move theorem](../spokes/PROOF.md#3-one-pile-and-a-finite-game) already implies an eventual additive period for each fixed pair of heaps, and the cap for the auxiliary pile follows from Beideman et al., Lemma 7. Here a single compressed state gives an explicit common bound and describes all the remaining coordinates. The [boundary theorem](../auxiliary-nim/PROOF.md) allows most of the history to be discarded.

The [Zushi workshop](https://github.com/suii00/2026-zushi-math-workshop-public/tree/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-1/01-proof) already proved the period counterexample at $(a,b)=(1,24)$. Their [later analysis](https://github.com/suii00/2026-zushi-math-workshop-public/blob/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-28/simplicial/Moving.md) studies the unused values and gives bounds for the period at one middle stone. The example here uses their period for an all-moves puzzle. The least period is checked separately by comparing all smaller shifts on one complete repeated block. A mismatch one step before the stated onset excludes any earlier onset for that period.

We searched by the article and preprint titles, “Auxiliary Nim”, “SetNim”, “Circular Nim”, the problem numbers, the author names, “nonrecursive”, “threshold” and “periodicity” in papers, discussions and public code. The search did not locate this compressed formula and all-move description. It cannot establish priority.

Developed with OpenAI Codex. The Lean proofs cover the game criterion, move ranges, block comparison, common period bound and rays. The explicit matrix notation, rational generating function, algorithm implementation and concrete examples are checked on paper or by computation. No external review is claimed.
