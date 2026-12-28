# Search for a generalization to more than two diagrams

28 December 2026 UTC. This record concerns the extension only. For existing
solutions of Lyudogovskiy’s two-diagram conjecture see [the original search
and its correction](STATUS.md).

**Question checked.** Take any positive number d of ordered Ferrers diagrams
with a fixed total of squares. Maximize the sum of the numbers of distinct
row lengths, and connect pairs of configurations by a single-square transfer.
Let w(r) be the minimum total for score r. If w(r) ≤ q < w(r+1), compare
the graph at q to the graph at q+r+d.

1. Are the two graphs isomorphic when q+1 < w(r+1)?
2. At equality, are the additional edges in bijection with a balanced
   ordered tuple of staircases of score r+1 and two nonconsecutive corners
   (corners on different sides always qualify)?

**Verdict for both general statements, before further work — no solution
found at this generality.** The d = 2 cases have prior solutions.
This is an extension to investigate and carries no claim of priority.

**Related evidence.** [Lyudogovskiy, §6](https://arxiv.org/pdf/2612.35794v1#page=6)
asks about pairs only. The arguments of [Blake Stone](https://github.com/blakestone-x/math/blob/2f60be06333cfdec262077d444660198e731ae93/Combinatorics/Lyudogovskiy-Conjecture6-1-Partition-Graph-Stabilization-Edge-Jumps-1542/paper.tex),
[Matthew Eucaristo](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/partition-offsets/README.md) and [Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ac932119ed878fefa2138e3e59c521141cb4ddc7/adjacent-math/partition-graph-staircase/paper/StaircaseStabilityConjecture.md) address both
two-diagram families. The ordered quadruples in those arguments are labels
for a pair of diagrams. [Zixuan He, 20 December 2026, Theorem 2](https://worldresearchstate.com/research/papers/WRS-P011455/v/1/paper.pdf#page=4)
treats distances and adjacency at a fixed profile. This is a related
special case. No objection to these papers or conflicting status for the
general statement was found. No external proof or code from these projects
was used to generate our proof.

**Searches.** The original paper, its citation record and limitations were
checked as in [STATUS.md](STATUS.md). The WRS full-text index (13,927
versions in the retrieved directory) had no paper with both “Lyudogovskiy”
and “multipartitions”, or the combinations listed below. Direct GitHub
searches were also used. Unpublished and poorly indexed work may be missing.

```text
python skills/check-if-solved/scripts/status_lookup.py search "multipartitions" --refresh
python skills/check-if-solved/scripts/status_lookup.py search "removable corners"
python skills/check-if-solved/scripts/status_lookup.py search "partition maximizers"
WRS full text — lyudogovskiy multipartitions
WRS full text — multipartitions transfer graphs
WRS full text — multipartition staircase graphs
WRS full text — multipartitions removable corners
GitHub code — "Lyudogovskiy" "multipartitions"
GitHub code — "partition graph" "arbitrary" "2612.35794"
GitHub code — "2612.35794" "ordered"
"Lyudogovskiy" "multipartitions" graph stabilization staircase "distinct" partition graph tuples 2026 2025
"partition graph" "multipartitions" "staircase" maximizers degree edges moving boxes proof 2026
"multipartitions" maximum number of removable corners move one cell graph stability extremal vertices higher colors
"Lyudogovskiy" "more than two" partition graphs "Conjecture 6.1" generalization colored pairs triples isomorphisms 2026
"maximum" "removable nodes" multipartitions number of corners maximisers edges Young graph transfer common predecessor
"maximum" "multipartitions" "distinct parts" staircases colored moving a cell ordered tuple partitions link edge count h stabilization graphs 2025 2026
"maximizers" "partition graph" conjecture 6.1 triples generalized more shapes 2026 site:github.com OR site:zenodo.org OR site:github.io
"2612.35794" "generalization" "multipartitions" github Lean proof site:arxiv.org OR site:github.com OR site:zenodo.org OR site:worldresearchstate.com
"partition graph" "maximizers" pairs of Ferrers diagrams "stable" MathOverflow OEIS Lyudogovskiy errors proof conjecture published December 2026
"Lyudogovskiy" "maximizing partitions" "tuple" multipartition graph stabilization conjecture "partition-offsets" objections gap correction
```
