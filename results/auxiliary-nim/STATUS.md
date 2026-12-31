# Source and scope

**31 December 2026.** The question is Conjecture 3 in Section 3.3.3 of Endre Boros, Vladimir Gurvich, Nhan Bao Ho and Kazuhisa Makino, [On the Sprague–Grundy function of extensions of proper Nim](https://doi.org/10.1007/s00182-020-00707-3). We use [the authors' second preprint, p. 15](https://arxiv.org/pdf/1504.06926v2#page=15), condition (15). Their $x_0,x_1,x_2$ are $a,b,c$ here and $u$ is their sum.

They ask for equality to the sum when $M=2^k$, $M/2<b<a+b<M$, $b\le c$ and $c$ lies within $a$ of a multiple of $M$. The [proof](PROOF.md) needs only $b<M$ and the distance hypothesis. The [formal statement](lean/Window.lean) writes distance as two inequalities over natural numbers. It also identifies the least auxiliary size that gives equality for every middle pile through a chosen bound.

## Previous results

* Beideman, Bowen and Müyesser, [The Sprague–Grundy function for some selective compound games](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=11), INTEGERS 20 (2020), G4. Their Lemma 7 explicitly covers a special case of Conjecture 3 and solves Conjecture 2. Their [Theorem 5](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=14) gives the power-of-two witness formula. We reprove the part used here so the argument and the Lean proof are self-contained.
* The adjacent large-pile questions are separate. Theorem 4 in the same paper addresses odd fixed piles. The [Zushi workshop proof](https://github.com/suii00/2026-zushi-math-workshop-public/tree/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-1/01-proof) already gives a counterexample at 24 to the proposed period in Conjecture 5. This entry makes no claim to either result.

A search by both paper titles, the preprint numbers, author combinations, “Auxiliary Nim”, “Tetris extensions”, “Conjecture 3” and related terms in public papers, mathematical discussions and GitHub did not turn up a general resolution of the boundary question. This is a report of what we located. It cannot establish priority.

The proof and verification code were developed with OpenAI Codex. The proof has a kernel check, with no claim of external peer review.
