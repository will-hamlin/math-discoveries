# Prior work and scope of the column result

We checked three sets of related questions on 29 December 2026 UTC.
The present entry treats **paths of identical columns**. It covers
the ten connected shapes through four vertices, the pentagon, and a
five-vertex fan. Our questions about other shapes and wraparound along
the length are included to delimit the search. They are outside the
twelve conclusions of this entry.

The problem and the results on the first three paths are due to
[Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1).
Their §6 asks broadly about strong solutions, larger rectangles and
other graph classes. No assertion about all twelve shapes or monotonicity
under edge additions is attributed to them. The four-row result and the
complete-column rule are also available in this collection. We use
those as checks. We make no priority claim.

## Identical columns in a line

Research check on 29 December 2026 UTC. Use the [rules](README.md) and the [cylinder conventions below](#cylinders-and-tori). Instead of a column of squares, take copies of a fixed finite connected simple graph $H$. Join equal vertices in consecutive columns. We ask the following additional questions.

1. Can one classify *every* position after the opening in LinkStones on $H\square P_n$ by a finite automaton for every connected $H$ on at most four vertices and all $n\ge1$? **Partial.** Our four-row result gives one case. No comprehensive answer found.
2. Which openings win, and which player wins initially? **Partial.** Oginuma and Shinoda cover the initial outcomes for the three paths with at most three vertices. No full classification for all such $H$ located. Earlier special cases on short cylinders are listed in the [cylinder check](#cylinders-and-tori).
3. What happens for $H=K_m$ or $H=C_m$ with larger $m$? **No general classification found** for arbitrary numbers of columns. We also searched for these cases with wraparound in the long direction. The authors' toroidal period 22 concerns $m=3$ only.

The [original source, Section 6](https://arxiv.org/pdf/2612.31793v1#page=12) explicitly raises general graph families, not these particular Cartesian-product statements. It is a level 2 preprint. The [modular composition project](https://github.com/blakestone-x/math/blob/b3613dac84fe94e5804131c687f1f44d93a4111e/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex) gives results on substitution, split and block graphs, including a bound in the modular width. In substitution every outside neighbor sees a whole module. Here edges between consecutive columns form a matching. Except for a single vertex, the column is not such a module. The result therefore gives no direct solution to these strips. We read the statements for scope without relying on these results.

Neither the previously checked citation and discussion records nor the added searches surfaced a conflicting solution or standing objection. See the [joint search](../cube-six/STATUS.md) for related claims and access limits. Index coverage is imperfect. We make no claim of publication priority.

Additional queries on 29 December 2026, using the local status records, GitHub and web search.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones product"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones prisms"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones strips"
LinkStones product
LinkStones prisms
LinkStones strips
LinkStones periodic
"LinkStones" Cartesian product of connected graph and path strategy solver 2026 grids last move wins
"LinkStones" game on prisms stack of cliques star diamond path strips 2026 2025 solved Shinoda
"LinkStones" "P_n" winner periodic small width products 2026 clique chain K4×Pn K1,3
"LinkStones" "Cartesian" product graph formal proof GitHub Zenodo Lean error comment
"LinkStones" "cylinder" five rows 5 x n torus 2025 2026 outcome last player  conjecture withdrawn
"LinkStones" small fixed graph times path column games solved "2612.31793" GitHub questions research circular grid period proof
```

## Five and six sites

Search recorded on 29 December 2026 UTC, following [the product search](#identical-columns-in-a-line) and the check for larger rectangles.

1. For each connected simple graph $H$ with five or six vertices and every width $n\ge 1$, does a finite automaton on column occupancy sets recognize precisely the losing positions of LinkStones on $H\square P_n$ after an opening? **No full result found.** We include cycles, stars, complete bipartite graphs, and graphs formed by adding or deleting edges.
2. What are the winning starts, the winner, and the least eventual periods of these patterns for each such $H$? **Partly solved.** Complete graphs have the room criterion from our preceding work. Short widths and some individual cases are covered elsewhere. We found no solution for all widths of all these shapes.
3. Can this also be done for larger fixed stars, cycles, and complete bipartite graphs? **No solution found for the general families.** A complete graph is included in these checks only as a control.

[Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=12), level 2 preprint, solve ordinary rectangles with at most three rows, earlier circular and toroidal cases, and trees. They ask about rectangles with four or more rows, other graph classes and strong solutions. The cases for each fixed shape here are our formulation. [Stone's review](https://github.com/blakestone-x/math/blob/3a6746dbe3338a2c1376ebf68cd964b9458dfb4e/research-review/2026-12-22/README.md) lists the composition, split and block classes described in the preceding check. [Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/35523cf5e625a74a181509bf90d3abaf5ab6b4f5/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md) treats clique and cycle blocks. A strip containing adjoining induced squares, for example an ordinary rectangle with at least three columns and two rows, is outside that hypothesis. There is no implication to these full families. No conflicting records, relevant proof objections or recent claims appeared. See [the joint search](../cube-six/STATUS.md) for citation counts, forums and unavailable sources. We did not rebuild proofs on unrelated graph families. This is a search record, not evidence of priority.

Additional local, GitHub, and web queries on 29 December 2026 UTC follow.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones automaton"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones strip"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones bipartite"
LinkStones automaton
LinkStones strip
LinkStones prism graph
LinkStones bipartite
"LinkStones" layers connected five vertices strip "Cartesian" products strong strategy 2025 2026
"LinkStones" "path" Cartesian product graph width five prism complete bipartite trees strong solution cylinder cycle regular language
"LinkStones" finite automaton games periodic results finite strips 5 6 fixed graphs matching grid graph
"LinkStones" 勝敗 直積 グラフ 5行 6行 周期 ゲーム 完全二部グラフ 2026
"LinkStones" graph product finite state automaton solved 2026 2612.31793v1 questions proofs error comment "period"
"LinkStones" five 5xN cylinders 2026 counterexample proof site:github.com OR site:zenodo.org
"LinkStones" "diamonds" 5 6 cylinder fixed 5-width proof 2025 2026 path product site:mathoverflow.net OR site:scirate.com OR site:arxiv.org
```

## Cylinders and tori

Search of 29 December 2026 UTC. We use the same game as in the [ordinary rectangle game](README.md). An opening takes one vertex. A later move takes any nonempty subset of vacant neighbors of earlier stones. The last player wins.

### Statements checked

Here $P_m$ is a path and $C_m$ has the same vertices with the two ends joined. We use the simple graph convention, ignoring loops and duplicate edges when $m=1$ or $2$. We ask who wins, which openings win and whether a fixed finite automaton decides all subsequent positions for each fixed short side. Length $n$ ranges over all positive integers.

1. $P_3$ or $P_4$ across, with a cycle $C_n$ along the length. **No solution found for either infinite family.** These are the circular boards in the source.
2. $C_4$ or $C_3$ across, with a path $P_n$ along the length. **No general solution found.** These are ordinary cylinders with fixed circumference. Short lengths one and two also occur in the authors' circular results after transposition.
3. $C_4$ across, with $C_n$ along the length. **No general solution found.** The paper states the toroidal winner for $C_3$ across, a different family.
4. For each family above we found **no full classification of the openings or automaton for all legal positions**. We make no claim that any automaton must exist.

### Evidence

Oginuma and Shinoda, [*A New Combinatorial Game, LinkStones*](https://arxiv.org/pdf/2612.31793v1#page=2), 19 December 2026, level 2 preprint. Theorem 2 treats paths across of one and two vertices, with cycles of varying length along the board. [Theorem 9](https://arxiv.org/pdf/2612.31793v1#page=7) states a period-22 rule for $C_3$ by $C_n$ with a proof outline. The paper expressly distinguishes the circular and toroidal settings. These targets extend its families. We do not attribute an unstated conjecture to the authors.

The [public project index](https://github.com/Matthew-Eucaristo/math-problems/blob/063d294b80f75ea8e76d2dfff05e90410760179d/docs/records.json) lists LinkStones results on split graphs, [trees of cliques](https://github.com/Matthew-Eucaristo/math-problems/blob/063d294b80f75ea8e76d2dfff05e90410760179d/problems/linkstones-blocks/README.md) and [common frontiers](https://github.com/Matthew-Eucaristo/math-problems/blob/063d294b80f75ea8e76d2dfff05e90410760179d/problems/linkstones-common-grundy/README.md). None classifies these cylinders or tori. The results on other classes and the unavailable sources appear in the [existing search record](../cube-six/STATUS.md). No objection, contradicting record or newer solution for these families was located. We read for relevance and did not rerun unrelated proofs. Indexes can miss unpublished or recent work.

### Searches

Additional queries, 29 December 2026. The first three are local status lookups. The next six are GitHub code and issue searches. The final six are web queries.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones circular"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones toroidal"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones cylinder"
LinkStones circular
LinkStones toroidal
LinkStones cylinder
LinkStones Shinoda Lean
"LinkStones" "circular"
"LinkStones" "toroidal"
"LinkStones" "circular" 3 × N 4 × N first player wins 2026 proof games
"LinkStones" cylinder 2025 2026 toroidal four rows 4 × N length period graph solution
"LinkStones" winner cyclic cartesian products cycles paths P3 C4 Oginuma Shinoda proof solved
"LinkStones" torus graph game 周期 ゲーム 円環 勝敗 必勝法 2025 2026 円筒 3行 4行 荻沼
"LinkStones" circular toroidal proofs Lean counterexample site:github.com OR site:zenodo.org
"LinkStones" "2612.31793" comment error solved withdrawn toroidal results site:mathoverflow.net OR site:github.com OR site:scirate.com OR site:arxiv.org
```
