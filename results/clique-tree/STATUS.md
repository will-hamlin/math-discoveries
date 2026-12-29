# LinkStones on a tree of disjoint complete graphs

Status check, 29 December 2026 UTC. We use the rules and sources of the [joint search](../cube-six/STATUS.md). Our graph is the Cartesian product $T\square K_m$ for an arbitrary nonempty finite tree $T$ and integer $m\ge1$. The vertices are pairs $(v,i)$ with $v\in V(T)$ and $1\le i\le m$. Two distinct vertices are adjacent when they have the same $v$, or have equal $i$ and adjacent tree vertices. Each tree edge joins disjoint rooms by a perfect matching.

1. Is there an explicit rule for every winning opening and the initial winner for the entire family? **Partly solved.** The case $m=1$ is the original tree game. Short paths and some small products have also been treated. We found no general answer.
2. Is there an explicit test for all positions after the opening and a winning move from each winning position, computable in time linear in the tree size given the occupied counts, apart from writing the move? **No solution found for the family.** We ask separately about the validity of discarding the identities of the occupied vertices in each room. **No general proof found.**
3. Can the path case be solved uniformly for arbitrary $m$ and arbitrary path lengths, including a closed form for all winning opening columns? **No general solution found.** The additional product queries are below.

4. Does the second player win exactly when we can mark some vertices of $T$ so that the unmarked ones pair along edges, every path of marked vertices has fewer than $m$ vertices, and every unmarked vertex can step onto a path of $m-1$ marked vertices? A path of zero vertices needs no step. Is the marking then unique? **Partly solved for the equivalence and no general uniqueness result found.** For $m=1$ it becomes Theorem 12. No criterion of this kind was found for arbitrary capacities, including the case $m=2$ of a marked independent dominating set with perfectly matched complement.

## Evidence and scope

Oginuma and Shinoda, [*A New Combinatorial Game, LinkStones*](https://arxiv.org/pdf/2612.31793v1#page=12), December 2026, level 2 preprint. Section 6 raises generalization of the tree result to other families. Their tree criterion says that the second player wins on a tree precisely when it has a perfect matching. They do not propose the particular products or criterion we test. Each graph with $m\ge2$ and a tree edge contains an induced four-cycle. It is not a tree, a block graph or a split graph. The case $m=2$ and $T$ a path is a two-row rectangle. The [paper's cylinder and torus sections](https://arxiv.org/pdf/2612.31793v1#page=7) concern different families.

The phrase “tree of cliques” has another meaning. [Eucaristo's result](https://github.com/Matthew-Eucaristo/math-problems/blob/063d294b80f75ea8e76d2dfff05e90410760179d/problems/linkstones-blocks/README.md) starts with one vertex and attaches a clique at one common vertex. Its block cover criterion applies to that construction. Here the rooms share no vertices. [Stone's substitution manuscript](https://github.com/blakestone-x/math/blob/b3613dac84fe94e5804131c687f1f44d93a4111e/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex) treats modules whose external neighbors are adjacent to all their vertices, unlike the matching edges between our rooms. These public arguments, treated as level 2 for scope, give no general rule for these products. The domination test in the substitution work concerns occupied vertices inside a module. The block and cactus work in the joint search does not cover the family either. For example, two adjacent triangles with matching edges have several cycles sharing edges.

No contradictory record, targeted objection or later claim settling the full statements surfaced. We checked the definitions of the closest results and did not rebuild unrelated formalizations. Citation and forum checks, unavailable sources and limits on coverage are recorded in the joint search. Indexes can miss recent work. No claim of priority.

## Additional searches

All on 29 December 2026 UTC. The log combines local status lookups, GitHub code and issue searches, and web queries.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones tree"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones clique"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones Cartesian"
LinkStones tree
LinkStones clique
LinkStones Cartesian
"LinkStones" "tree"
"LinkStones" "clique"
"LinkStones" "Cartesian product" "tree" clique matching columns tree of cliques maximum threshold 2026 2025
"LinkStones" "K_m" path tree finite strong game solutions graph winner tree prism "cliques" 2026
"LinkStones" game graph recursive algorithm for Cartesian products clique path cycle 2026 contest problem solved Oginuma
"LinkStones" tree of cliques connected by perfect matchings solution proof Lean site:github.com OR site:zenodo.org
"LinkStones" "2612.31793" clique matching tree generalization products error gap withdrawn comments
"LinkStones" 木 完全グラフ 直積 積 ゲーム 勝敗 2025 2026 完全マッチング
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones dominating"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones diameter"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones prism"
LinkStones dominating
LinkStones diameter
LinkStones prism
"LinkStones" tree "perfect matching" "Cartesian product" independent dominating set matching graph diameter clique 2026
"LinkStones" paired dominating independent rooms K2 tree prism graph partition matching win criterion 2025 2026
"LinkStones" tree prism cliques deletion induced forest diameter 2612.31793 Lean matching site:github.com OR site:zenodo.org
"LinkStones" "prism" "tree" second player strategy error withdrawal solved proof generalization
"LinkStones" 木 完全マッチング 直積 直径 2026 勝敗 閉路
```

## Product queries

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
