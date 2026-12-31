# Sources and scope

Balaji R. Kadam, Matthieu Dufour and Silvia Heubach ask when the all-ones vector is the only invariant in [Open Problem 2, p. 29](https://arxiv.org/pdf/2604.02587v1#page=29). We follow their use of **nonzero** zero-one directions. The all-zero direction would be automatic in every game. As in their Definition 3.1, translations are considered only when both endpoints are nonnegative. Lemma 3.6 explains why a known invariant lets one lift winning moves. Theorem 2.9 and Remark 3.3 discuss the five-pile cycle and its special structure.

The [answer](PROOF.md) gives two necessary and sufficient conditions using only the outcomes of games with one pile fixed at zero. The first checks whether a common lift can move between two boundary losses. The second tests two-colorings against opposite-color translations in the deletions. The general characterization can involve infinite sets. The [finite special case](PROOF.md#additive-deletions) applies when every deletion has losing positions closed under addition. It uses the earlier [finite recognition result](../setnim-covers/) and the algebraic equivalences of [Horrocks](https://doi.org/10.37236/356).

The pentagon's position formula was already known. The operation replacing a pile with several equal copies at losing positions is [Ehrenborg and Steingrímsson's Corollary 6.11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v3i1r9/pdf#page=22). We use these examples to illustrate the general test.

On 31 December 2026 we checked the cited articles and searched by article name, problem number, “invariant vectors”, “SetNim”, “CircularNim”, “simplicial Nim”, “all ones”, “deletions” and related phrases, including public code and workshop notes. No general characterization via the two tests turned up in the sources checked. This cannot establish priority. The distinct conjecture classifying all circular windows remains outside the claim here.

Developed with OpenAI Codex. The general proofs received a Lean kernel check. We make no claim of external peer review.
