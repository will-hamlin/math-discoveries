# Star Kayles and one extra heap

Search completed 29 December 2026 UTC, before computation. We use the
[2020 journal version](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=21)
of Beideman, Bowen and Müyesser, *The Sprague-Grundy function for some
selective compound games*, INTEGERS 20, G4, pages 20–21, evidence level
5. Also [arXiv:1802.08700](https://arxiv.org/abs/1802.08700).

## Exact questions and findings

At each turn choose a vertex and delete any nonempty set of edges
incident with it. The last move wins. The value is the mex of the
values after one move. Periodic in the paper means eventually periodic,
as evidenced by the example of Kayles and Theorem 7.

1. **Partly solved.** In Conjecture 2, fix an integer $s\ge0$. Attach
   $s$ one-edge arms and one arm of length $n$ to the same center.
   As $n$ varies, is the sequence of values eventually periodic with
   a period divisible by 12? No general answer found. The authors
   report computation for small stars. For $s=0,1$ the graph is a
   path and the familiar period 12 applies. Other cases have prior
   computational evidence below. A stronger reading requires the
   **least** eventual period to be divisible by 12. We found no
   theorem covering all star sizes under either reading.
2. **Partly solved.** Question 6 asks for a proof at parameter two
   from periodicity of ordinary Kayles alone, avoiding their Theorem 7.
   Figure 4 shows four short arms and one long arm for parameter five.
   The statement for parameter one and this figure use $s=k-1$.
   Literally, the prose in Definition 7 says a star on $k$ vertices,
   giving $s=k-2$ for $k\ge2$. Either convention makes parameter two
   a path, possibly with one extra edge. A first branching example
   has $s=2$. We include that interpretation separately. A proof
   for all $s$ would resolve the indexing issue.
3. **No general solution found.** The authors also suggest replacing
   the star by any fixed finite graph with a path of $n$ edges attached
   to a specified vertex. We checked eventual periodicity of the full
   value and the weaker question of predicting the winner for every
   large $n$. This generality is a direction of research, separate from
   the numbered conjecture.
4. **No solution found.** Conjecture 3 asks if the game on a path of
   $n$ edges in selective compound with one Nim stone has eventually
   periodic values. Each turn plays one or both of these two components.
   The same question for a fixed auxiliary pile of any size, or with
   two or more path components, is a related extension.

## Scope of earlier work

* [Calkin, James, Janoski, Leggett, Richards, Sitaraman and Thomas,
  *Computing Strategies for Graphical Nim*](https://www.math.clemson.edu/~kevja/PAPERS/GraphicalNIM-REU.pdf#page=5)
  studies precisely this edge rule. Its §4 treats a path of $N$ edges
  with one extra edge at a fixed interior index, especially indices
  1 and 16. Figure 1 reports period 12 from $N=156$ at index 1. Thus
  there is already evidence at $s=2,n=N-1$. This is a numerical
  observation in the passage checked, level 1 for the infinite pattern.
  The more general definition of caterpillar in that section does not
  make this table a proof for arbitrary numbers of short arms.
* [Huggan and Stevens, §1](https://math.colgate.edu/~integers/q86/q86.pdf)
  also study varying rays of stars. Arc Kayles deletes one chosen edge
  and all incident edges, a different rule. [Node Kayles](https://journals-sol.sbc.org.br/index.php/jbcs/article/download/7462/4204)
  chooses a vertex and excludes its neighbors. Both papers are level 5
  for their respective games. [Interval connected subtraction](https://github.com/alvinhhh/solved-conjectures/blob/12d5289b8f8719eb0b8c7dd860d43bcdbb7a3ec6/results/attachment-periods/INTERVAL.md)
  requires deleting vertices and preserving connectivity.
* [A Lean project on the same 2020 paper](https://github.com/Wangwy-sjtu/lean-conjecture-proofs/blob/1cb7f2ffd935be8e89dba7a86bd41bc16629db77/problems/SelectiveCompound/README.md)
  answers Question 3 of §3.1 about a **fixed game, growing auxiliary
  pile**. Its review explicitly distinguishes the two Kayles questions.
  The variables in Conjecture 3 go the other way. The threshold,
  even if sharp, gives no eventual period here. We inspected this
  claim for relevance and did not use it or rebuild that project.
* [MathDB 338530](https://mathdb.com/p/338530/periodicity-conjecture-for-star-kayles-games)
  and [338531](https://mathdb.com/p/338531/periodicity-conjecture-for-kayles-n-boxplus-1)
  displayed zero posted solutions in the versions accessible on the
  search date. The source preprint, paper title, related papers,
  repository claims, public problem pages, objections and GitHub
  issues were searched. We found no conflicting general theorem or
  objection. The Clemson server sometimes failed certificate checks.
  Indexed copies of both the paper and the earlier
  [write-up](https://cecas.clemson.edu/~kevja/REU/2009/Graph-NIM-WriteUp.pdf)
  were accessible. We did not repeat the old computations for all
  caterpillars. No priority claim. Indexes can miss recent results.

## Searches

Queries on 29 December 2026 UTC. First the project's keyword indexes,
then GitHub files and issues, followed by web and citation searches.

```text
python skills/check-if-solved/scripts/status_lookup.py search "StarKayles"
python skills/check-if-solved/scripts/status_lookup.py search "Kayles selective"
python skills/check-if-solved/scripts/status_lookup.py search "Beideman Bowen"
python skills/check-if-solved/scripts/status_lookup.py search "Auxiliary Kayles"
python skills/check-if-solved/scripts/status_lookup.py search "Kayles periodicity"
STARKAYLES
"Star Kayles" periodic
"Beideman" "Kayles"
"Auxiliary Nim" "Beideman"
"Auxiliary Kayles"
"Kayles" periodicity star
"338530" "Kayles"
"338531" "Kayles"
"STARKAYLES" conjecture periodic proof solved "Kayles" 2026 2025
"Star Kayles" game period "Beideman" "Conjecture" graph Green Hackenbush KAYLES path graph Grundy values attached star
"STARKAYLES" Kayles conjecture 2 graph game general proof branch length n period 12 solved
"The Sprague-Grundy function for some selective compound games" cited by 2026 "Kayles" conjectures Aux Nim periodicity new preprint
"Beideman" "Bowen" "Müyesser" Nim conjecture "Kayles" periodicity 2026 2025 graph theorem arxiv new
"selective compound" Kayles *1 periodicity threshold counterexample 2025 2026 Sprague Grundy question
"Kayles" graph broom star consisting of long handle general periodicity Sprague Grundy values path attached graph remove edges adjacent to vertex octal kayles
"Kayles" graph tree take any subset of edges incident to a vertex graph Nim broom subdivided star Grundy numbers periodicity 12
"Graph Nim" remove nonempty subset of edges incident to a vertex path attached fixed graph Kayles rooted tree star SG values period eventually periodic theorem
"StarKayles" OR "Beideman" Kayles Lean proof conjecture solved site:github.com OR site:zenodo.org OR site:mathoverflow.net
"STARKAYLES" graph conjecture proof solution periodicity counterexample error gap withdrawn comment
"Auxiliary Nim" "Beideman" selective compound conjecture period proof Kayles site:github.com OR site:zenodo.org OR site:mathoverflow.net
"Graph NIM" "caterpillar" Youngs 2009 Grundy Kayles 12 Clemson star game
"Graph-NIM-WriteUp.pdf" vertex edge Kayles Nim arxiv 2009
Sprague-Grundy vertex shared incident edge removal Graph Nim on caterpillars star tree sequence conjecture Beideman
"periodicity conjecture for star-Kayles" 338530 solutions solved evidence proofs 2026 mathdb
"star-Kayles" Beideman Müyesser (2025 OR 2026) star kayles SG-function fixed path Nim general conjecture solution periodicity proof
"Graph Nim" "Kayles" "incident" deleting some edges adjacent vertices Nim on graphs period path extending 12 game star period
"The Sprague-Grundy function for some selective compound games" "periodic" open problems 2025 citing articles counterexample published erratum
periodicity "Kayles" star Nim tree line graph clique removal impartial game adjacent subsets octal Grundy SG period graph "12" 2026
site:github.com "StarKayles" OR "Beideman" "338530" game auxiliary graph conjecture
"Computing Strategies for Graphical Nim" caterpillar conjecture period 12 graph nim general fixed legs one leg
"Graph Nim" "Kayles" "caterpillar" Clemson REU graph nim general fixed star legs period theorem "incident"
"GRAPHICAL NIM" "Caterpillars" Grundy recurrence multiple legs one star periodic game Fremlin 2026
site:clemson.edu Graphical Nim 2009 "caterpillars" "period" "theorem" all lengths first few conjecture Graph Nim periodicity game path one end
site:clemson.edu/ "Graph-NIM" Caterpillar path one leg "periodic" star length k multiple legs conjecture NIM game unbounded
"GraphNim-Paper.pdf" Clemson authors Graphical Nim 2009 Kayles
"Impartial Games on Graphs" Solving Kayles via Dynamic Programming king "node Kayles" path game periodicity 2026
"graph nim" edge removal incident same vertex kayles "period" generalized star graph impartial game "12" powers nimber computed caterpillar conjecture 2025
"selective compound games" ("Müyesser" OR "Muyesser") periodicity conjecture note gap fixed star Kayles comments erratum
"Computing Strategies for Graphical Nim" "periodic" one leg theorem general proof caterpillars citations comment gap
"The Sprague-Grundy function for some selective compound games" citations periodicity graph attachments star multiple arms "Conjecture 2" 2025 2026 errata computer solved
"StarKayles" conjecture proof Wang graph Nim path generalized branches resolution incorrect error flaw withdrawal
```
