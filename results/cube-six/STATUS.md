# LinkStones on the six-dimensional cube and four-row boards

Literature check before investigation, 29 December 2026 UTC.

## Questions

1. On the 64 six-bit strings, join two when they differ in exactly one coordinate.
   Who wins LinkStones from the empty board? Can one give a strategy covering
   every possible response? As a stronger question, which sizes of the second
   move admit a winning strategy?
2. On an ordinary 4 by n rectangular board, which player wins for each positive
   n? Which individual openings are winning? There is no wraparound.

In both cases the opening takes one vertex. A later turn takes any nonempty
subset of previously vacant neighbors of the occupied set. Each placement
must be legal at the beginning of that turn. The last player to move wins.

**Initial verdict.** No solution found for the six-dimensional winner, a full
strategy, or the general four-row question in the sources checked. The reply
classification is partly solved. The size-five reply loses for the second player.
For small rectangles the authors' results for at most three rows also apply
after transposing the board. This is a dated search with no priority claim.

## Evidence and limits

* [Oginuma and Shinoda, arXiv:2612.31793v1](https://arxiv.org/pdf/2612.31793v1)
  (19 December 2026, single preprint, level 2). Sections 2 and 5 give these
  rules. Theorem 11 gives the winners in dimensions 1 through 5. The remark
  following it and [Section 6](https://arxiv.org/pdf/2612.31793v1#page=12)
  explicitly leave higher dimensions and the general rectangular problem
  from four rows onward for further work. The authors give no prediction for
  dimension six. The version page listed only v1.
* [Eucaristo’s Q036](https://github.com/Matthew-Eucaristo/math-problems/blob/d549cdcd61f1fcdbcdc98d940f50ea126d81ce5c/docs/explore/q36.html)
  records the six reply classes and explicitly reports no winner.
  The [program](https://github.com/Matthew-Eucaristo/math-problems/blob/d549cdcd61f1fcdbcdc98d940f50ea126d81ce5c/scripts/checks/games.py)
  only counts those classes (source read, not rebuilt).
* [The Omega Institute’s public investigation](https://github.com/the-omega-institute/trureturing/issues/47934)
  reports that a bounded search was inconclusive. A
  [later comment](https://github.com/the-omega-institute/trureturing/issues/47934#issuecomment-8169994612)
  gives a direct proof for the size-five response. The sixth unit vector
  is playable and touches no unavailable vertex. It can be added to a winning
  move elsewhere, or taken alone if the rest is losing.
  The [size-six comment](https://github.com/the-omega-institute/trureturing/issues/47934#issuecomment-8170103595)
  gives a necessary triangle condition on the untaken pairs. Both arguments
  check directly (level 1 comments). Neither purports to solve the full game.
* [Eucaristo on split graphs](https://github.com/Matthew-Eucaristo/math-problems/blob/d549cdcd61f1fcdbcdc98d940f50ea126d81ce5c/problems/linkstones-split/README.md),
  [Stone on substitution](https://github.com/blakestone-x/math/blob/ec0742de0b22341ab3e9fc53c529d719508ed95b/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex)
  and [Infinilux on cactus graphs](https://github.com/Infinilux/xiaoti-kuangzuo/blob/2680dd593da8f7e0661d0371cd5ac544bce2fa9f/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md)
  address different families or give reductions. The first two explicitly
  discuss the boundary of their results. The last concerns blocks that are
  cycles or cliques. The cube and the four-row rectangular family do not have
  this property. These results were screened for scope, not independently rebuilt.
* Our [ordinary 8 by 8 result](https://github.com/will-hamlin/math-discoveries/tree/167be0f6391dff50f5fd3d6e86b4c7576d7cbf9e/results/linkstones)
  concerns a different graph on 64 vertices. It uses the same observation
  about an isolated playable vertex.
* [OpenAlex](https://openalex.org/W7253928208) returned zero citations.
  All five comments on the GitHub investigation were read. No conflicting
  winner, standing objection or solution announcement turned up. SciRate
  returned 403, Semantic Scholar 429 and the earlier Japanese proceedings
  page 502. Search indexing and unpublished work are outside this check.

## Queries on 29 December 2026

The first three queries searched the local skill's OpenAI and Erdős status
indexes. The next group searched GitHub files and issues. The rest are web
queries in English and Japanese.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones hypercube" --refresh
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones rectangular"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones graph"
LinkStones hypercube
LinkStones Q6
LinkStones rectangular
LinkStones 4xN
LinkStones Oginuma
"LinkStones" "hypercube"
"LinkStones"
"LinkStones" "Q6" hypercube winner 2026 solved higher dimensions
"LinkStones" 6-dimensional hypercube sixth cube outcome Shinoda 2025 2026
"Linkstones" game hypercube 64 binary strings coins choose neighbors unconquered subset impartial game strategy
"LinkStones" 4×n board closed form periodicity rectangle winner four rows 2026
"LinkStones" four row game solver 4xN period 2026 proof 2025
"LinkStones" ゲーム 4行 盤面 勝敗 必勝 2026 超立方体 6次元
"LinkStones" game preprint Oginuma Shinoda 2612.31793 solved comments proof "winner" -site:arxiv.org
"LinkStones" solver "proof" graph game hypercube OR rectangular OR game site:github.com OR site:zenodo.org
"2612.31793" LinkStones solution error gap withdrawn replies citations hypercube solved research 2026
impartial positional game choose subset vertices adjacent earlier stones last wins "selective" grids hypercubes 2025 2026
"LinkStones" conjecture arxiv game 8×8 other rectangles comments discussion site:papex.org OR site:scirate.com OR site:mathoverflow.net OR site:zenodo.org
site:zenodo.org "LinkStones" Shinoda proof Lean Oginuma game winner
"新たなゲーム" "LinkStones" 先手 後手 小木沼 荻沼 超立方体 盤面 2025 2026 4×n
"LinkStones" "超立方体" 数学 ゲーム 2026 6次元 勝敗 先手 盤面
"LinkStones" hypercube site:github.com proof Lean counterexample graph game 2026
```
