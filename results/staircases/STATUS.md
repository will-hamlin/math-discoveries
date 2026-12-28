# Literature check on 28 December 2026 UTC

**Updated verdict for all four claims — solved.** A direct GitHub code
search after our formal proof was complete found earlier solutions.
This supersedes the initial web search below.

* [Blake Stone’s manuscript, dated 23 December 2026](https://github.com/blakestone-x/math/blob/2f60be06333cfdec262077d444660198e731ae93/Combinatorics/Lyudogovskiy-Conjecture6-1-Partition-Graph-Stabilization-Edge-Jumps-1542/paper.tex), gives both
  stable ranges and both formulas. Its argument separates edges within
  a profile from those between different profiles. The linked
  [overview](https://github.com/blakestone-x/math/blob/2f60be06333cfdec262077d444660198e731ae93/Combinatorics/Lyudogovskiy-Conjecture6-1-Partition-Graph-Stabilization-Edge-Jumps-1542/README.md) describes the scope of the audits.
* [Matthew Eucaristo’s proof](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/partition-offsets/README.md) gives both isomorphisms and both
  formulas using diagonals. It describes the parts proved in Lean and
  those left to written reasoning. [The accompanying file](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/partition-offsets/Stability.lean)
  covers the within-profile result. I saw no admissions in that file
  and did not rebuild that project.
* [Infinilux’s proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ac932119ed878fefa2138e3e59c521141cb4ddc7/adjacent-math/partition-graph-staircase/paper/StaircaseStabilityConjecture.md) treats both families with the same
  thresholds and formulas. It separates the cases of fixed and changing
  profiles.
* [Zixuan He, Theorem 2](https://worldresearchstate.com/research/papers/WRS-P011455/v/1/paper.pdf#page=4)
  treats the related fixed-profile problem.

These are checkable written arguments. No standing objection was located.
The first three cover the same two graph families and quadratic differences.
Our independent proof works directly with multisets of rows and
counts exceptional edges from the two endpoints’ union.

## Initial status check

The target is Conjecture 6.1 in Fedor B. Lyudogovskiy, [Degree Maximizers near a Staircase in the Partition Graph](https://arxiv.org/pdf/2612.35794v1#page=6), posted 9 December 2026. In the graph H(q) of §1, vertices are ordered pairs of integer partitions of total weight q maximizing the sum of their two numbers of distinct parts. Edges move a single cell between or within the diagrams. Write e(q) for its number of edges.

* For each integer h ≥ 0 are H(k² + h) mutually isomorphic for all integers k ≥ h+2?
* For each integer h ≥ 0 are H(k(k+1) + h) mutually isomorphic for all integers k ≥ h+1?
* For h ≥ 0, is e((h+1)²+h) − e((h+2)²+h) equal to 2h²+h+1?
* For h ≥ 1, is e(h(h+1)+h) − e((h+1)(h+2)+h) equal to 4h²−2h+2?

The initial search found no solution. It was incomplete. See the updated verdict above.

The primary preprint (level 2) proves a different fixed-q result and supplies computational evidence for the changing-q conjecture. It reports checking edge-set stabilization for h ≤ 6 through k = 13, and the two edge-count differences through h = 10. No conflicting status or credible claim of resolution was found. [OpenAlex W7254015421](https://openalex.org/W7254015421) showed no citations.

Other hits address [maximum degree and profiles](https://arxiv.org/abs/2603.27248), or local simplex thresholds and boundaries ([March preprint](https://arxiv.org/abs/2603.23228), [related Lean results](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Partitions/LyudogovskiyBoundary.html)). They address different questions. The repository lookup returned only unrelated results about partitioning the edges of graphs.

Direct SciRate access returned 403 and the Semantic Scholar API returned 429. I used the original paper, the abstract and version page, OpenAlex and indexed discussions instead. The search does not cover unpublished work.

Search log on 28 December 2026 UTC

```text
python skills/check-if-solved/scripts/status_lookup.py search "partition graph"
python skills/check-if-solved/scripts/status_lookup.py search "Lyudogovskiy"
python skills/check-if-solved/scripts/status_lookup.py search "degree maximizers"
"2612.35794" "Conjecture 6.1" Lyudogovskiy staircase edge counts proof preprint
"Degree Maximizers near a Staircase" Conjecture 6.1 solved counterexample proof isomorphism 2026
Lyudogovskiy partition graph degree maximizers edge counts offset proof 2026 2025 stable quadratic
two staircases Ferrers diagrams move one box maximizing distinct row sizes count edges partitions of integer near triangular numbers
Young lattice bipartition graph consecutive staircase offset adjacency maximum distinct parts Lyndogovskiy sum of distinct sizes
"2612.35794" OR "Degree Maximizers near a Staircase" citing gap error comments withdrawn -site:arxiv.org
"Lyudogovskiy" "partition graph" Lean proof site:github.com OR site:zenodo.org OR site:github.io
"2612.35794" proof site:github.com OR site:zenodo.org OR site:rainwangphy.github.io OR site:the-omega-institute.github.io
"Conjecture 6.1" partition graph staircase Lyudogovskiy 2026 "edge" site:zenodo.org OR site:arxiv.org OR site:github.io
"2612.35794" site:scirate.com OR site:mathoverflow.net OR site:x.com OR site:reddit.com OR site:mathstodon.xyz
```

Further web and GitHub searches on 28 December 2026 UTC are recorded below.

```text
"2612.35794" site:github.com OR site:huggingface.co OR site:zenodo.org OR site:github.io OR site:researchgate.net OR site:arxiv.org "staircase" "conjecture" proof solutions
"Degree Maximizers near a Staircase" "proof" Lyudogovskiy 2026 December after:2026-12-19 theorem stabilization
"Lyudogovskiy" "edge counts" stabilization or graph isomorphic "Conjecture 6.1" 2026 after:2026-12-19
"A366461" "staircase" "isomorphic" partitions maximizers conjecture solve edge counts "quadratic" 2026
"Людоговский" "графе разбиений" лестницы "рёбер" изоморфизмы 2026 максимизаторы степеней
GitHub code — "2612.35794"
GitHub issues — "2612.35794" is:public
GitHub code — "2612.35794" "ordered"
WRS full text — 2612 35794
WRS full text — lyudogovskiy
"When the partition graphs stabilize" "error" "correction" "Lyudogovskiy" Eucaristo gap
"Blake Stone" "Lyudogovskiy" proof stabilization error gap "6.1" 1542
"Infinilux" "Lyudogovskiy" Conjecture 6.1 gap error withdrawal partition graph
"Lyudogovskiy" "6.1" site:worldresearchstate.com OR site:arxiv.org "k+1" proof stabilized "partition graph"
```
