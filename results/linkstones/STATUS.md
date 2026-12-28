# Literature check on 28 December 2026 UTC

**Statement checked before starting the search.** Which player has a
winning strategy from an empty, ordinary 8 × 8 board in LinkStones? The first
move is one stone. A later move may occupy any nonempty subset of empty
squares sharing an edge with an older stone. Last move wins.

**Pre-investigation verdict.** No solution found in the records searched.
This is a dated account of the search. It neither establishes priority nor
covers unpublished work.

**Expanded check after verification.** GitHub code search returned
[Matthew Eucaristo’s solution on split graphs](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/linkstones-split/README.md),
[Blake Stone’s manuscript on graph classes and modular composition](https://github.com/blakestone-x/math/blob/3db42f79fd95f165d3f183d34e41e12df0b788b5/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex)
and [Infinilux’s work on block and cactus graphs](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ac932119ed878fefa2138e3e59c521141cb4ddc7/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md).
All three explicitly leave the standard 8 × 8 board outside their results.
The first two also use the observation that an isolated playable vertex
is winning. The [Proof Index entry for the chessboard](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/docs/explore/q35.html)
lists it as a separate question. The [WRS full-text directory](https://worldresearchstate.com/research/text/)
had 13,927 indexed versions when checked. It returned no page with
“LinkStones”, “Oginuma” or “31793”. I found no earlier answer for the
standard board in these sources.

**Primary source.** Hiromi Oginuma and Masato Shinoda, [*A New Combinatorial
Game, LinkStones: Definition and Properties*](https://arxiv.org/abs/2612.31793v1),
19 December 2026. This preprint
states the rules in §2, gives outcomes for rectangular boards with up to
three rows in §3, and lists the ordinary 8 × 8 board among the open questions
in §6. It does not predict a particular winner. The authors identify their
paper as an expanded English revision of a Japanese workshop paper from
2025. Results on periodic boards or other graphs do not settle this case.

**Other claims and conflicts.** No matching claim of a proof or conflicting
status record surfaced. The [Japanese combinatorial game workshop
page](https://sites.google.com/view/jcgtw/研究集会) discusses the game on
graphs. [OpenAlex record W7253928208](https://openalex.org/W7253928208)
showed no citations at the time of the check. The repository lookup
returned no match for either search term below.

**Access limits.** The original Japanese IPSJ proceedings timed out, direct
access to the SciRate discussion returned 403, and the Semantic Scholar API
returned 429. Alternative sources included the authors' English preprint,
indexed search snippets and OpenAlex. Unindexed discussions and private
work are outside this check.

**Search log, 28 December 2026 UTC.** Some queries also covered the related
four-row and hypercube problems listed by the authors. The result in this
package is solely for the 8 × 8 case.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones" --refresh
python skills/check-if-solved/scripts/status_lookup.py search "selective sum"
"LinkStones" game 8x8 solution solver winner Oginuma Shinoda 2026
"LinkStones" "8×8" 4 x N game computer solve winner github proof 2026
"LinkStones" ゲーム リンクストーンズ 解析 勝敗 8×8 2025 2026 大木 小木沼
"LinkStones" "Shinoda" solution proof site:github.com OR site:zenodo.org OR site:mathoverflow.net
"LinkStones" "4×" ゲーム 4行 盤面 勝敗 必勝 Oginuma 8 2026 荻沼
impartial game choose any subset of neighbors connected set last vertex wins selective compound game 2025 2026 rectangular grids
"LinkStones" proof winner "2612.31793" error OR gap OR solved OR comments OR citing
"LinkStones" site:github.com solver OR solution OR Lean OR proof
"LinkStones" site:zenodo.org game proof solution OR counterexample
"LinkStones" hypercube Q6 win solved 2026 Oginuma 2025
"LinkStones" game 2026 strategy -site:arxiv.org -site:symmetricfunctions.com -site:scirate.com
"LinkStones" "先手" 新たなゲーム 必勝 2026 2025
"LinkStones" 先手勝ち ８×８ 荻沼 弘実 篠田 正人 ゲーム 情報処理
"LinkStones" 盤面 8x8 リンクストーンズ 解析 組合せゲーム 必勝 2026 -site:arxiv.org
"LinkStones" 8x8 winning "corner" arxiv game proof solver github "LinkStones" -fandom -gems
"LinkStones" "Oginuma" arXiv 2612.31793 math game site:x.com OR site:github.com OR site:zenodo.org OR site:mathstodon.xyz OR site:huggingface.co
```

Follow-up searches on the same day also found no earlier solution.

```text
"2612.31793" "8" solve LinkStones trureturing AFTD
"LinkStones" solution proof site:trureturing.com OR site:trureturing.org OR site:aftd.ai OR site:aftd.github.io OR site:mathstodon.xyz OR site:valkyrie-labs.com
"LinkStones" "8x8" game "AFTD" OR "trureturing" solves Oginuma site:github.com OR site:huggingface.co OR site:zenodo.org
"2612.31793" "corner" OR "first" OR "solution" OR "solved" -site:arxiv.org -site:scirate.com -site:arxiv.gg
"LinkStones" "first player" winner "board" verifiable 8-by-8 -site:arxiv.org
"LinkStones" site:the-omega-institute.github.io OR site:rainwangphy.github.io OR site:trureturing.org
"2612.31793" site:rainwangphy.github.io OR site:the-omega-institute.github.io OR site:github.com OR site:trureturing.com
"Oginuma" "Shinoda" "LinkStones" computer first-player site:github.io OR site:openreview.net OR site:zenodo.org OR site:github.com
"LinkStones" OR "LinkStones solver" 8 by 8 second player "winning" "Oginuma" after:2026-12-19 -site:arxiv.org -site:scirate.com
GitHub code — "2612.31793"
GitHub code — "LinkStones" "Shinoda"
GitHub code — "LinkStones" "board"
GitHub code — "Oginuma" "8x8"
GitHub code — "LinkStones" "8×8"
GitHub code — "LinkStones" "corner" "board"
GitHub code — "LinkStones" "8x8"
GitHub code — "LinkStones" "chessboard"
GitHub issues — "LinkStones" "Oginuma" is:public
WRS full text — linkstones
WRS full text — oginuma
WRS full text — 2612 31793
"2612.31793" "LinkStones" site:worldresearchstate.com OR site:mathoverflow.net OR site:aristotle.harmonic.fun OR site:mathcollective.org
"LinkStones" (8x8 OR "chessboard" OR "8 × 8") "Proof Index" "Oginuma" winner strong solution counterexample -site:arxiv.org
"LinkStones" "board" site:openai.com OR site:deepmind.google OR site:openproblems.net OR site:ai-proofs.org OR site:alphaxiv.org OR site:zenodo.org OR site:openreview.net
"Linkstones" "First" "Spare" Oginuma or Shinoda solve "board" 8-by-8 github theorem proof -site:arxiv.org
```

## Which first moves win?

**Additional check, 28 December 2026 UTC.** For each of the 64 possible
placements of the first stone on the ordinary board, does the opponent
then have a winning strategy? The corner theorem above supplies one class
of answers. The verdict before investigating the other placements was
**no classification found**. The same primary source, citation check and
limitations apply. The GitHub search also returned Eucaristo’s
[block-graph criterion](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/linkstones-blocks/README.md)
and [common-frontier positions](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/linkstones-common-grundy/README.md).
A square grid has induced four-cycles, so it is not a block graph. After
one stone there are distant waiting cells with no playable neighbour and
others with at least one, so the common-frontier hypothesis fails. No
matching claim or conflicting record appeared.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones" --refresh
"LinkStones" "winning openings" 8x8 games Oginuma Shinoda 2026 2025
"LinkStones" which first moves win corners chessboard 2026 "8" analysis A1 B2
"LinkStones" 8 by 8 classification first stone losing positions first player solution "2612.31793"
"LinkStones" "8x8" winning starts classification strategy Lean proof site:github.com OR site:zenodo.org OR site:arxiv.org OR site:x.com
"LinkStones" classification of opening moves solution gap error board site:github.com OR site:math.stackexchange.com OR site:reddit.com OR site:mathoverflow.net OR site:scirate.com
ゲーム "LinkStones" 8×8 初手 必勝 先手 解明 抄録 2026 小木沼
GitHub code — "LinkStones" "winning openings"
GitHub code — "LinkStones" "opening" "8"
GitHub code — "LinkStones" "8x8"
GitHub code — "LinkStones" "winning" "corner"
GitHub code — "2612.31793"
```
