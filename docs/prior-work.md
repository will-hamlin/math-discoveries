# Prior work on the Nim, graph and Zeckendorf results

[Home](../README.md) · [Other ten entries](counter-games-priority.md) · [Verification](verification.md)

Reviewed on 31 December 2026 in Denver (1 January 2027 UTC). Two findings change how these results should be described.

* **Entry 34 is a separate proof of known results.** The [earlier argument for Conjecture 5.6](https://github.com/FlareZ123/sniper/blob/9d0a061a3296be0a4cea15da899bf674019b26d9/problems/well-ve-covered-girth/im-results/q56-complete-candidate-agent71.md) and [the explicit seven-cycle theorem](https://github.com/FlareZ123/sniper/blob/ae43b62dde6f2419197781132282cdb1c5a99cec/problems/well-ve-covered-girth/im-results/independent-q56-review-agent38.md#L61-L71) have separate commits on December 9. Our [correction](../results/girth-seven/STATUS.md) includes two additional Lean solutions to the conjecture.
* **Entry 26 has a known algebraic answer.** [Horrocks, Theorem 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r84/pdf#page=6), appeared in 2010. The sharp finite test is the part to compare separately.

The times below are [GitHub push events on main](https://github.com/will-hamlin/math-discoveries/activity) on December 31, displayed in Mountain Standard Time. Each links to the commit GitHub recorded for that push. The left column links to the sources and qualifications for each result. These timestamps document this repository’s history. They cannot settle the order in which people discovered or circulated a proof.

## Nim and selective compounds

We compared [Boros et al., condition (15)](https://arxiv.org/pdf/1504.06926v2#page=15), [Kadam, Dufour and Heubach, §8](https://arxiv.org/pdf/2604.02587v1#page=28), and [Beideman, Bowen and Müyesser, §3](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=18). Three distinctions matter.

* The [Zushi counterexample](https://github.com/suii00/2026-zushi-math-workshop-public/blob/c064cc373f0ab041bf1dc812eb2dd569d5e1843b/research-round-5/setnim-conjecture2/HANDOFF.md) concerns **Conjecture 2**. Entry 27 concerns **Open Problem 2** in the same paper.
* The [Zushi workshop](https://github.com/suii00/2026-zushi-math-workshop-public/blob/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-28/simplicial/Moving.md) already studied the moving end heap with one auxiliary stone. There is also an [earlier general argument](https://github.com/suii00/2026-zushi-math-workshop-public/blob/7b3da7d2a76d1538accd4388aff4ce194ae18e4c/research-round-27/simplicial/Frontier.md) about period multipliers.
* [Question 3](https://github.com/aliromman/math/tree/8788c03370e826d85caef6c0b6cb485924351faf/conjectures/SelectiveCompound) grows the auxiliary heap. Question 2 grows an ordinary heap. Question 5 varies the underlying game.

| Entry and sources | Push (MST) | Comparison with earlier work |
| --- | --- | --- |
| [25 · Auxiliary Nim](../results/auxiliary-nim/STATUS.md) | [15:36:13](https://github.com/will-hamlin/math-discoveries/commit/ac91494dd276e30d7258ad18bdc2bcbd42bf7b29) | Boros et al., Conjecture 3. Beideman, Bowen and Müyesser already give the power-of-two witness and a special case. The proof here covers the full distance condition and identifies the least uniform auxiliary size. |
| [26 · SetNim covers](../results/setnim-covers/STATUS.md) | [15:44:23](https://github.com/will-hamlin/math-discoveries/commit/9e6434ee3baab706591086b0f633c67435cc7ae5) | **Earlier algebraic answer.** Horrocks’s Theorem 12 already implies the equivalence in Open Problem 1. We did not locate the sharp height bound or the minimal-cover test there. |
| [27 · SetNim boundary](../results/setnim-boundary/STATUS.md) | [15:49:46](https://github.com/will-hamlin/math-discoveries/commit/a138d071461d5e016b82a3f5cef8d771ff04e8d2) | Open Problem 2 asks when the only nonzero invariant is the all-ones vector. Entry 27 gives a boundary criterion and a finite test under extra hypotheses. The known pentagon and pile duplication examples are illustrations. |
| [29 · Four-pile SetNim](../results/nim-transfer/STATUS.md) | [16:02:28](https://github.com/will-hamlin/math-discoveries/commit/e29a3a30f08b1e020614be35b0df5061f30e354d) | The disjoint-sum reduction is standard and Zushi already found the period example. Entry 29 gives a common finite formula for Open Problem 3 and all winning moves. The larger circular game remains separate. |
| [30 · Many ordinary heaps](../results/many-heaps/STATUS.md) | [16:15:29](https://github.com/will-hamlin/math-discoveries/commit/7e7ec8affb4660b2eb82ef255dbe7968f28d0ddc) | Prior work implies eventual periodicity for a single fixed instance. Entry 30 gives a uniform bound across auxiliary sizes and restricts prime divisors of the least period. |
| [31 · One extra stone](../results/one-stone/STATUS.md) | [16:26:40](https://github.com/will-hamlin/math-discoveries/commit/bfcd4cf7f8b978faf06f5fc7d4147df3d90d42bb) | The paper already notes that ordinary periodicity does not suffice. The scope here includes a three-value unbounded example, the two-value obstruction and a criterion for Question 5. The general criterion can require infinitely many tests. |

## Graphs and Zeckendorf games

For comparison, [classical Fibonacci play](https://github.com/QuantQJ/palomar-zeckendorf-game/blob/5fcf4459b7ada6ebf5d9aedff63f5f189507b97c/Challenge.lean), [the longest classical game](https://arxiv.org/abs/2612.21935v1), [the generalized game](https://arxiv.org/pdf/1809.04883#page=10) and [the multibranch game](https://arxiv.org/pdf/2612.21319v1#page=5) have different scopes. The [longest-game notes in October](https://github.com/Jayeskumar/ai_lab/blob/cd04206b6256d894a05cdac6eb1ac14d0bd6bc3c/proofs/paper/C19.md) also treat the classical case. A [separate manuscript](https://github.com/blakestone-x/math/blob/24d992fa388a0f20352724a22b9ded60ba632aae/Number-Theory/Alberti-ZeckendorfGame-LongestLazyGap-AllCutoffLocalCLT-SharpSecondOrder-20261229/manuscript.tex) studies the ordinary lazy decomposition. These sources help delimit entries 35, 36 and 38.

| Entry and sources | Push (MST) | Comparison with earlier work |
| --- | --- | --- |
| [34 · Girth seven](../results/girth-seven/STATUS.md) | [17:12:02](https://github.com/will-hamlin/math-discoveries/commit/719556ad0544424aadacad3a750b3a04147d7942) | **Both results have precedents.** The conjecture and the degree-free characterization appear in earlier work. This entry gives a separate Lean proof. |
| [35 · Longest plays](../results/zeckendorf/STATUS.md) | [17:24:07](https://github.com/will-hamlin/math-discoveries/commit/c166c42e068decbce375be54fac5f1f754c07b30) | Alberti et al. proved the Fibonacci case. The extension here covers constant positive coefficients and fixed windows. It does not cover every linear recurrence. |
| [36 · Tribonacci](../results/tribonacci/STATUS.md) | [17:30:38](https://github.com/will-hamlin/math-discoveries/commit/12f74e7c6ca001771b1c24d2a237705c5dadf564) | The source proposes the largest-input policy in Conjecture 3.5. This note proves it for the constant-coefficient family and obtains the interval of attainable lengths. The ordinary Fibonacci case has predecessors. |
| [38 · Branches](../results/branches/STATUS.md) | [17:42:44](https://github.com/will-hamlin/math-discoveries/commit/f87a901a6a6dbd975a702a2f5f6e813d363f7799) | Earlier work defines the game and studies bounds and terminal states. Entry 38 identifies exactly when a single move can use another branch in a longest play. |

### The nonconstant recurrence

Entries 39–42 and 44 use the [nonconstant recurrence](https://www.fq.math.ca/Papers1/58-5/boldyriew1.pdf) of Bołdyriew et al. The [preprint](https://arxiv.org/abs/2009.12475) numbers the strategy conjecture 7.7 and the journal version numbers it 6.7. The [formal problem collection](https://github.com/cmu-l3/reuF2F/blob/230023d821dff5f58d18446ce6dab0b588205c9f/lean/reuF2F/boldyriew2020extending.lean) records questions from that paper. The statement of a conjecture is evidence of the question’s history.

| Entry and sources | Push (MST) | Comparison with earlier work |
| --- | --- | --- |
| [39 · No splits](../results/no-split/STATUS.md) | [17:52:18](https://github.com/will-hamlin/math-discoveries/commit/3aef9b63510f36bf82e83c495748cc5f6dbcb9b1) | The strategy and combine recurrence are in the source. This note proves the conjecture for starts at sequence terms and obtains the winner’s period of eight. |
| [40 · Shortest-game slope](../results/combine-constant/STATUS.md) | [17:56:56](https://github.com/will-hamlin/math-discoveries/commit/d3a1c840f411875e3bb79b899840378b7822cd6f) | The normalized numerical estimate was published. This entry evaluates the ratio exactly and identifies extremizers of the error. The unnormalized count diverges. |
| [41 · Variable recurrence](../results/variable-game/STATUS.md) | [18:02:41](https://github.com/will-hamlin/math-discoveries/commit/6696612272c015dd8bf287bf6b36b3d69d61e791) | The minimum and a general upper bound were known for the original sequence. Entry 41 gives the exact maximum, all possible lengths and an extension to variable positive coefficients. |
| [42 · Digit laws](../results/digit-laws/STATUS.md) | [18:10:36](https://github.com/will-hamlin/math-discoveries/commit/d830af698951e0734ce2565bd292cb04421083c4) | The Gaussian and gap questions appear in the source. A formal statement of the Gaussian question also exists. This note treats a fixed base and varying integers, including a joint local law and a limiting expected count of one third for gaps of size at least three. |
| [44 · Every starting integer](../results/all-starts/STATUS.md) | [18:19:46](https://github.com/will-hamlin/math-discoveries/commit/0205b212abf8a7ec345e18fbf97693ac4cf7dff0) | This builds on the source’s combine formula and the sequence-term analysis in entry 39. The winner rule includes all starts. The parity failure at 74 tests a natural extension proposed here. |

### Winners and teams

The central comparisons are [Miller, Sosis and Ye, Theorems 1.6–1.10](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=3), their [future work](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=17), and [Cusenza et al., Theorems 1.6 and 1.7](https://www.fq.math.ca/Papers/59-4/miller10182020.pdf#page=2).

| Entry and sources | Push (MST) | Comparison with earlier work |
| --- | --- | --- |
| [45 · Two-player thresholds](../results/winner-thresholds/STATUS.md) | [18:29:05](https://github.com/will-hamlin/math-discoveries/commit/77b85e98c0658a4730b549d9d506f30453a87936) | The eventual winner and a sufficient cutoff were known. Entry 45 gives the least cutoff for each parameter pair and the exact decision below it. |
| [47 · Individual winners](../results/multiplayer/STATUS.md) | [18:35:53](https://github.com/will-hamlin/math-discoveries/commit/2fd5e8ff83d1a0015d277f76ed09357a3b173dc7) | The authors have a sufficient bound. Entry 47 identifies every forcing seat and the sharp cutoffs for at least c + 2 players. This is an individual guarantee against all other seats. |
| [48 · Printed team bound](../results/team-bound/STATUS.md) | [18:39:05](https://github.com/will-hamlin/math-discoveries/commit/f1a5f31e1f68d29f6eb81c614f59a3d85fb692f6) | The two 16-unit examples contradict Theorem 1.9 as printed. Its proof invokes extra conditions. We have not found an earlier correction of this particular statement. |
| [50 · Corrected team bound](../results/team-repair/STATUS.md) | [18:44:51](https://github.com/will-hamlin/math-discoveries/commit/0ee55a42906c3607e96957932e17f58bdd2ea037) | The authors use a shortening argument. This note gives a sufficient replacement with team size independent of team count. It assumes equal consecutive blocks and makes no claim of optimality. |
| [52 · Two allies](../results/two-allies/STATUS.md) | [18:50:56](https://github.com/will-hamlin/math-discoveries/commit/22eae6e7084bc62854063b2839adf9f50e574cca) | Earlier bounds are 30 and 32 in the ordinary game and 36 in the generalized one. This entry gives the sharp thresholds over all placements for six or more players. The finite and unbounded parts use different checks. |

The [five-player extension](../results/five-players/STATUS.md) was checked after the twenty pushes listed here. The two published bounds above both assume at least six players.

## Limits of the review

The review used the original articles, references and citing-paper searches, public code and commit searches, and problem catalogues. Searches included alternate names for the games, theorem numbers, thresholds and corrections. Code search by itself missed the older graph results. Searching commit messages and following links within the repositories recovered them. Manuscript dates and current public availability do not prove when those repositories became public.

For the remaining scoped claims we found no exact earlier match in the sources reviewed. This is a limited search, with incomplete coverage of recent papers, unpublished work and unindexed repositories. We welcome corrections with a dated source and the matching statement. Proof verification and independent human review are separate from this search.
