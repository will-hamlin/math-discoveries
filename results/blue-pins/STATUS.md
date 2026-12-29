# How much does the splitting rule itself imply?

Status checked 29 December 2026 UTC. This is a test of a possible proof
of [the main problem](../star-kayles/STATUS.md), following the search for a general
bound. We did not find a published conjecture making this extra claim.

1. **No solution found.** Let K be the ordinary Kayles value and
   E(n) an eventually periodic sequence of subsets of a fixed finite set
   of nonnegative integers. Must every sequence formed by taking the
   smallest missing value from E(n) and all x(i) XOR K(j) for i+j+1=n
   or i+j+2=n stay bounded? This only tests the information supplied by
   periodicity of options outside the cut. The question in this form is
   our own. It drops the requirement that E come from a fixed graph.
2. **No solution found.** Same question with the retained piece on the
   left carrying a marker, with permission to switch to ordinary Kayles
   or to one of finitely many small piles at designated lengths. No
   assertion about arbitrary octal games is intended.

3. **No solution found.** What if a marked strip must be cut after an
   allowed number of surviving pins on the left, with allowed lengths
   chosen by a fixed periodic pattern? The left part keeps that rule and
   the detached right part plays ordinary Kayles. Is the sequence of
   game values bounded for every pattern? This is a separate version
   of the same test. The marked strip can only lose one or two pins.
   We constructed the question as a possible obstruction to bounding
   the recurrence. We found no earlier post stating this exact game.
   Ordinary and partisan Kayles do not have this restriction on the
   prefix in one special piece.

## Closest sources

* [Beideman, Bowen and Müyesser, 2020, pp. 20–21](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=21),
  refereed, level 5 for the rules. They ask about periodicity of the game
  on actual stars, actual fixed graphs, and a selective compound. Their
  finite subtraction argument uses a uniform bound on the number of
  moves and does not allow our splits. Their discussion of arbitrary
  sequences of games dropping structural conditions does not retain
  the exact ordinary Kayles path on the right. The [MathDB star
  page](https://mathdb.com/p/338530/periodicity-conjecture-for-star-kayles-games)
  had no posted solutions.
* [Eggimann and Grigoruk](https://hexagonmath.org/pdf/2612.02164v1)
  and [Henriksson](https://hexagonmath.org/pdf/2612.07850v1) report
  bounded nonperiodic examples for finite octal games. Their rules
  allow specified removal amounts, with two copies of the same type of
  heap as the result of a split. Both reports are preprints, taken as
  level 2 for this relevance check. We have not checked their proofs.
  Such examples cannot disprove a bound on the sequence in part 1.
* Q. Gu's related [Zenodo paper](https://doi.org/10.5281/zenodo.25217462)
  is described as an **unbounded** example for an ordinary finite octal
  game in the two other accounts cited here. Direct access to records
  25185172 and 25217462 failed. Claim seen, source not read. This is
  level 1 here for a different problem. The [CC0 repository of
  Yokouchi](https://github.com/tatesoto/finite-octal-games) reports
  undecidability results varying a permitted splitting amount in octal
  games. The [withdrawal notice](https://hexagonmath.org/2612.03073v1)
  redirects readers to that edition. We read the definitions and
  summaries for relevance, level 2, without checking those proofs.
  Neither a split into two identical heaps of a different game nor
  changing the amount removed in a split gives the asymmetric recursion
  in part 1. These sources were checked because of recent claims about
  Guy's conjecture. We make no assessment of that conjecture here.

No direct objections or conflicting records about the asymmetric
recursion were found. No claim to priority. The surrounding open
question is [Conjecture 2](../star-kayles/STATUS.md), whose extra graph requirement
is crucial. There is no dedicated discussion page for our test.

## Queries on 29 December 2026

```text
python skills/check-if-solved/scripts/status_lookup.py search "Kayles periodicity"
python skills/check-if-solved/scripts/status_lookup.py search "periodic octal"
python skills/check-if-solved/scripts/status_lookup.py search "unbounded nimbers"
Kayles game left fragment retaining marker periodic option to remove all or lose marker unbounded Grundy values path game
periodic forcing mex recursion xor octal games unbounded nimbers add periodic moves Kayles path moving coin graph
Gambling games changing rules periodically marked end take break Kayles non-periodic bounded subtraction game Grundy values fixed boundary unbounded sequence
"Kayles" partition periodic extra choices attached end unbounded nim-sequence 2026 2025 taking breaking
"Kayles" "unbounded" Grundy numbers take-and-break games periodic (2025 OR 2026) sequence marked heap
"Kayles" "periodic" vertex graph Nim fixed game attaching graph "Beideman" question 6 2026 citations
site:github.com "Kayles" period unbounded periodic Sprague Grundy conjecture Lean proof counterexample octal games
site:zenodo.org "Kayles" nimbers periodicity unbounded counterexample octal games proof
site:mathoverflow.net octal games non periodic Kayles "unbounded" short splitting graphs conjecture error 2026 2025
"Kayles" "periodicity" Beideman "comment" gap error star marked extra moves theorem
"Kayles" "marker" octal end unequal splitting take breaking unbounded impartial game periodic generating graphs
"octal games" "unbounded" values counterexample periodicity finite taking splitting with colors heap sizes arithmetic sequence
"octal games" period unbounded regular language restricted option values mex recursion addition sprague-grundy numbers ruleset marked heaps
"octal games" "unbounded" periodicity "Eggimann" site:hexagonmath.org finite one splitting
"counterexample" "octal games" periodicity unbounded nim sequence 2026 error gap comments Guy Eggimann Grigoruk
"Kayles" "unbounded" finite octal game 2026 "nim-sequence" site:hexagonmath.org
"A finite octal game whose nim-sequence is not ultimately periodic" Gu game splitting unbounded Kayles counterexample error comment withdrawal proof 2026
"Kayles" periodic marked pins first piece right piece unbounded nim sequence pins restricted positions token-take game turning tails
"periodic" "Kayles" colored pins restricted moves unbounded nimbers marked leftmost take-and-break games place one or two pins
"Kayles" periodic "left" "right" pin removal unequal piece cutting path unbounded Grundy games pins restricted positions 2025 2026
"Kayles" colored pins unbounded nim-sequence taking breaking game "periodic" marker left ends GitHub Zenodo Lean proof counterexample error
"Kayles" "marked" SG function one component periodic colored pins restriction graph games take and break "unbounded" site:mathoverflow.net OR site:github.com OR site:hexagonmath.org OR site:zenodo.org
"octal" colored heap "Kayles" taking breaking one piece ordinary pins period arithmetic periodicity free options moves marked row special counterexample
```
