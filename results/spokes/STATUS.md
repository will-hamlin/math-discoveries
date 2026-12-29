# Increasing the number of spokes

Status checked 29 December 2026 UTC. The edge-removal game and the
numbering of short spokes are as in the [star problem](../star-kayles/STATUS.md).
Our questions change the variable that grows.

1. **No solution found.** Fix a tail length $n$. For $s$ short spokes,
   let $g_s(n)$ be the Sprague–Grundy value. Is $g_s(n)-s$ eventually
   periodic in $s$? What are the first changes in least period?
   Does one period suffice for all tail lengths, with onsets allowed
   to differ? This is our own direction.
2. **No solution found.** Attach $s$ leaves at a fixed vertex of
   any fixed finite simple graph. Is the difference between the
   value and $s$ eventually periodic? Can the cutoff, the difference
   or the period be bounded from the finite graph? Does the same
   conclusion hold for a family of $s$ extra moves that can be
   spent alone in any positive quantity or combined in any quantity
   with a prescribed subset of the moves of a fixed finite impartial
   game? Each edge of that game has a fixed yes or no label. Pile size
   zero leaves the original game.
3. **Partly solved in limiting cases.** When every move of the
   fixed game can also spend extra stones, this is a selective
   compound, covered by work below. When none can, it is an ordinary
   disjoint sum, whose value is the XOR of the original value and $s$.
   Those two cases alone are outside our target.

## Scope of existing results

* [Beideman, Bowen and Müyesser, INTEGERS 20 (2020), G4](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=21)
  and the [MathDB page](https://mathdb.com/p/338530/periodicity-conjecture-for-star-kayles-games)
  ask about fixed stars and *growing path length*. The latter displayed
  zero solutions. Their earlier selective compound discussion permits
  a Nim reduction with every fixed-game move. See the [original
  search](../star-kayles/STATUS.md) for the related threshold claim and
  the Clemson path computations. This is a refereed source, level 5
  for the rules. We found no direct discussion page for the reversed
  question.
* Dress, Flammenkamp and Pink, [*Additive periodicity of the
  Sprague–Grundy function of certain Nim games*, §4](https://www.academia.edu/25603043/Additive_Periodicity_of_the_Sprague_Grundy_Function_of_Certain_Nim_Games),
  refereed, level 5, examine a finite set of eventual allowed pile
  differences $T(e)\subset\mathbb Z$ for each old edge $e$ in
  Definition 4(v). A labeled simultaneous edge allows all differences
  $0,\ldots,s$. Their Remark 5 concerns a mex with the entire previous
  row and a finite forbidden set $Y_s$ translating as a whole.
  [Askgaard, 2021, §1](https://math.colgate.edu/~integers/vg3/vg3.pdf),
  also level 5, studies that hypothesis and period bounds. Translation
  preserves cardinality. The raw set supplied by just one simultaneous
  edge already has $s+1$ distinct entries because a larger pile can
  always move to a smaller one. This is a related technique, and we
  found no statement there covering our mixed rule directly.
* We found no objections or matching solution for the mixed problem in
  the searched sources. The comparison to the papers concerns the
  scope of the hypotheses. A deduction from older techniques might
  still be possible. No priority claim.

## Queries on 29 December 2026

```text
python skills/check-if-solved/scripts/status_lookup.py search "graphical Nim"
python skills/check-if-solved/scripts/status_lookup.py search "additive periodicity"
python skills/check-if-solved/scripts/status_lookup.py search "arithmetic periodicity"
Graphical Nim shared endpoint edge graph nim adding leaves at fixed vertex many leaves value Sprague Grundy arithmetic progression eventual period star graph
"StarKayles" growing k fixed n arithmetic periodicity Sprague Grundy increasing number of short rays
Graph Nim delete any subset of edges meeting a vertex adding pendant edges star extra pile (2026 OR 2025) Grundy value linear additive periodicity graph Kayles
"sprague" "graphical nim" star adding leaves "period" take a subset of edges common vertex clique graph fixed graph 2026
"arithmetic periodicity" "mex" values finite set excluded sequences permutation Sprague-Grundy adding heap game generalization
Nim growing auxiliary heap may move with certain moves arithmetic periodicity selective compound periodicity theorem 2026 Sprague Grundy
"additive periodicity" "mex" periodic exclusion sets game Nim eventual additive periodic permutation forbidden positions values
"periodicity" "Beideman" "Kayles" fixed path arbitrary growing heap restricted selective compound games fixed moves Sprague-Grundy general theorem
"graphical nim" arithmetic periodic star moving spokes graph Nim extra leaves "proof" site:github.com OR site:zenodo.org OR site:mathoverflow.net
"star kayles" parameter k periodicity conjecture 338530 mathdb comments solution "counterexample" graph Nim (2025 OR 2026)
"Computing Strategies for Graphical Nim" citations fixed graph star increasing edges pendant fixed column "period" theorem
"Sprague-Grundy function for some selective compound games" cited additive periodicity partial selective compound auxiliary heap game gap error comment 2026
"additive periodicity" "Pink" Nim-like Sprague Grundy general graph game "arithmetic" Askgaard mex error objection
"additively periodic" nimbers "selective" add a nim pile options followers fixed game unbounded moves recurrence theorem overline games graph
"additive periodicity" "graphical" Nim Sprague Grundy "leaf" fixed number of edges graph auxiliary Nim proof Lean site:github.com OR site:zenodo.org
Wythoff additive periodicity mex permutation arbitrary periodic excluded set rook moves Allis Pink Askgaard linear number forbidden values growing set error gap withdrawn
"selective compound" "additively periodic" Nim Sprague Grundy partial compound games growing heap overlap disjunctive sum graph "Nim"
"additive periodicity" "T-extension" games Dress Flammenkamp Pink Wythoff "partial" unbounded extensions error gap
"Sprague-Grundy" growing star number of edges leaves partial selective compound vertex some subsets "GRAPH_G" Kayles vertex "fixed" graph sharing heap (2025 OR 2026)
add arbitrary number of identical moves with simultaneous reduction Nim heap periodic exclusion Nimbers "Askgaard" preperiod "error" graph games arithmetic periodicity comment
```
