# Sources and scope

Checked 31 December 2026.

[Beideman, Bowen and Müyesser, INTEGERS 20 (2020), G4, Section 3.1, Question 2](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=18) ask for a characterization when the last ordinary heap is sufficiently large. The first pile is auxiliary. We give an eventual arithmetic progression on each residue class, with a single onset and period bound across all auxiliary sizes and all fixed ordinary lists of bounded total. A separate algorithm computes the minimal eventual table for one instance. The universal bound is large and we make no assertion that it is optimal.

## Relationship to existing results

* [The earlier one-pile theorem](../spokes/PROOF.md#3-one-pile-and-a-finite-game) already implies eventual additive periodicity for any fixed instance. [The three-pile entry](../nim-transfer/PROOF.md) compresses the joint table in its special case.
* The [Zushi workshop's general two-pile theorem](https://github.com/suii00/2026-zushi-math-workshop-public/blob/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-27/simplicial/Frontier.md) bounds period multipliers by permutations in simplicial Nim. Adding an isolated heap to test the Grundy value puts ordinary Auxiliary Nim in that setting. The generic width there counts the auxiliary among the fixed piles and can use $2(a+s)$ bits. Their [analysis of a single auxiliary stone](https://github.com/suii00/2026-zushi-math-workshop-public/blob/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-28/simplicial/Moving.md) also tracks unused values. For this particular three-pile setting they obtain finer bounds. We credit their comparator idea. Here alignment and strict growth leave only $s$ bits for any auxiliary size, and a common-mark count proves the period restriction directly for arbitrary finite-depth games.
* Question 3 in the same article asks about growing the **auxiliary** pile. See the solutions of [Wangwy-sjtu](https://github.com/Wangwy-sjtu/lean-conjecture-proofs/tree/1cb7f2ffd935be8e89dba7a86bd41bc16629db77/problems/SelectiveCompound) and [aliromman](https://github.com/aliromman/math/tree/8788c03370e826d85caef6c0b6cb485924351faf/conjectures/SelectiveCompound). Applying their general depth bound directly to the game with the last pile included would use depth $s+c$. We adapt the latter common-value proof using the reserve of $c$ earlier columns. Our cutoff depends on $s$ alone.

The searches covered the preprint and journal titles, the question numbers, “Auxiliary Nim”, “selective compound”, “simplicial Nim”, “large last pile”, “additive periodicity”, public proof repositories and indexed follow-up discussions. We did not locate this joint bound. We make no priority claim.

## Verification

[Many.lean](lean/Many.lean) derives the move and mex properties. [Cap.lean](lean/Cap.lean) proves the cutoff. [Wires.lean](lean/Wires.lean) proves the one-row bound, including the copying argument. [Tails.lean](lean/Tails.lean) lifts it over rank for an arbitrary move relation with a depth function and a longest option at each nonterminal position. [Heaps.lean](lean/Heaps.lean) supplies the instance on lists. Lean permits any power of two $M>S$ and any common multiple $L$ of $1,\ldots,S$. The paper uses the smallest positive choices. The elementary prime-factor consequence, the Python implementation and the numerical example are outside the formal proof.

Developed with OpenAI Codex. No external review is claimed.
