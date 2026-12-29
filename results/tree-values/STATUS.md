# Sprague–Grundy values for LinkStones

Screened 29 December 2026 UTC. Start on a nonempty finite connected
simple graph with no stones. A first move chooses one vertex. Thereafter
take any nonempty subset of currently available vertices (vacancies next
to the old occupied set). The last player wins. A value is the least
nonnegative integer missing from the list of values after one turn.

* For the empty graph position on a tree, is the value bounded uniformly
  over all finite trees? What initial values occur and how large a tree
  is needed? Same questions for all finite connected graphs and for
  bounded degree. **Partly solved.** Paths are solved. The zero values
  on trees are characterized by perfect matchings. No general bound or
  realization theorem located.
* For a position after the opening on a tree, a cycle, or a spider
  (one central vertex with several disjoint paths leaving it), can one
  characterize the values or give a faster algorithm than full game-tree
  search? **Partly solved.** Paths, two chains and a common neighborhood
  result are known. No general characterization for trees was located.
* When hidden vacancies are independent with arbitrary available
  neighbors, how does the value depend on the incidences and the
  number of additional free moves? **Partly solved.** The equal
  neighborhood case is known. No formula covering all these positions
  found. A separate result on selective compounds handles a sufficiently
  large extra Nim heap, which is outside this search target.

[Oginuma and Shinoda, §6](https://arxiv.org/pdf/2612.31793v1#page=12),
19 December 2026, preprint level 2, identify values as a research
direction. Their Theorem 3 gives the empty path value 0 for even length
in vertices and 1 for odd. The two-end formulas use a pair of unit
chains. Theorem 12 gives the perfect matching criterion. [Slow k-Nim](https://arxiv.org/pdf/1508.05777)
is related to the chain case. Distinguish a choice of any subset from
[exactly k](https://arxiv.org/abs/2611.14546).
[Stone](https://github.com/blakestone-x/math/blob/61a318c5ecccc057cd3255122b08e46a717c53b1/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex) and [Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/f9517c6914f92fadfa50176cf748e3ea6eddbf37/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md)
specifically limit their results to outcomes/strategies.
[Eucaristo](https://github.com/Matthew-Eucaristo/math-problems/blob/b4beff3a14a0ad78ded864a6df34eb7f343631d4/problems/linkstones-common-grundy/README.md) proves the formula
$i$ for $i<w$ and $w+b+i$ otherwise when $w>0$ hidden vertices share
exactly the same $b>0$ available neighbors, with $i$ other available
sites. [His Lean proof](https://github.com/Matthew-Eucaristo/math-problems/blob/b4beff3a14a0ad78ded864a6df34eb7f343631d4/problems/linkstones-common-grundy/Grundy.lean)
is level 3 for that count recurrence. The code uses one less than
the positive counts for its two parameters, and we saw no placeholder
or added axiom. The graph reduction is on paper. We did not rebuild it.
When the entire position is available its value is the number of vacancies.

[Beideman, Bowen and Müyesser](https://math.colgate.edu/~integers/ug4/ug4.pdf)
study fixed games with extra Nim piles. [The later project](https://github.com/Wangwy-sjtu/lean-conjecture-proofs/blob/1cb7f2ffd935be8e89dba7a86bd41bc16629db77/problems/SelectiveCompound/README.md)
announces the sharp threshold for arbitrary finite games. We make no claim
for that threshold. The positions asked about above are specific to
LinkStones, including the empty position where exactly one move is allowed.

No conflicting records or standing objections located. The cube-six search log in the repository
gives other literature, OpenAlex and access limits. SciRate remained
unavailable. GitHub issue searches for the game with Grundy or Sprague
and the paper number with game returned no relevant thread. We did not
rebuild unrelated projects or inspect their full proof dependencies.
No priority claim.

## Searches on 29 December 2026 UTC

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones Grundy"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones nimber"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones selective"
python skills/check-if-solved/scripts/status_lookup.py search "selective compound"
python skills/check-if-solved/scripts/status_lookup.py search "auxiliary Nim"
python skills/check-if-solved/scripts/status_lookup.py search "slow k Nim"
LinkStones Grundy
LinkStones nimber
LinkStones mex
LinkStones "trees" SG
"LinkStones" "Sprague"
"LinkStones" "Grundy"
"2612.31793" game
"LinkStones" Sprague-Grundy nimber starting value tree graph opening unbounded 2026 2025
"LinkStones" "Grundy" initial position tree perfect matching mex path cycle Shinoda proof 2026
"LinkStones" forests selective sum impartial game branches values when first move free tree nimbers upper bound
"LinkStones" values graph Grundy solution Lean code site:github.com OR site:zenodo.org
"LinkStones" Grundy solved values Japanese ゲーム 木 グランディ数 リンクストーンズ 必勝法 2026 2025 even odd
"LinkStones" 2612.31793 cite Grundy nimbers errors gap comment withdrawn Shinoda Oginuma site:scirate.com OR site:arxiv.org OR site:mathoverflow.net OR site:github.com
"LinkStones" "Grundy" sum selective arbitrary starting position 2026 solved "initial" mathematical game 2025 trees
"LinkStones" Grundy value common frontier all hidden independent neighbors multiple neighborhoods graph proof counterexample 2026
"LinkStones" Oginuma Shinoda 2612.31793 cited by tree impartial graphs Japan paper GPW 2025 ゲーム 論文 graph game
"selective compound" nim slow moves trees Grundy numbers unit decrements any nonempty subset piles
Sprague Grundy numbers "slow" Moore Nim exact k all piles selective joinder repetition of chains selective compound rooted forests normal play
selective sum combinatorial games rooted tree poset move remove nonempty subset of minimal elements simultaneous Grundy values graph every nim value
selective compound impartial game Sprague Grundy values adding pile Nim moves arbitrary auxiliary nim eventual equality sum maximum height games
"selective compound" "Grundy" with a Nim heap additive nimber sequence Tetris function height of game proof
"auxiliary Nim" Sprague Grundy theorem selective sum increasing eventually equality graph game nim pile minimum
"LinkStones" "common" Grundy Eucaristo proof error gap withdrawn generalized graph 2026
"A New Combinatorial Game" "LinkStones" answer problem value site:zenodo.org OR site:github.com OR site:mathoverflow.net or conjecture 2026
"LinkStones" tree starting game value Grundy rank strategy exact result preprint graph game site:math.stackexchange.com OR site:oeis.org OR site:reddit.com
"selective compound" "Grundy" graph game general upper bound normal play partial Nim unrelated 2025 2026
"Slow k-nim" k=n selective compound unit piles all subset SG sequence n piles exact solution
"Slow" "selective" Moore nim all piles "Sprague-Grundy" CGT exact branches slow k all piles ON-OFF JM
```
