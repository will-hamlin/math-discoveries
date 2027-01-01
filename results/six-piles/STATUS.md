# Exact slow Nim, status before investigation

**[Follow-up on prior work](../../docs/counter-games-priority.md#28-six-piles).** The later check includes citing papers and the ATLAS formalization.

Checked 31 December 2026 UTC. Sort the nonnegative pile sizes, subtract one from each of exactly k positive coordinates, sort again. The player without a move loses. Call a losing position P. A P-shift is a fixed nonnegative nondecreasing vector added in order that preserves P membership in both directions, on the stated domain.

## Questions before our work

1. **No earlier solution located for either remainder.** For six piles and k = 3, is (0,0,0,2,2,2) a P-shift when the total is divisible by three? When the total leaves one? [Chikin, Gurvich, Knop, Paterson and Vyalyi (2021), INTEGERS 21, G4, pp. 2–3 and 7](https://math.colgate.edu/~integers/vg4/vg4.pdf#page=7) give the definitions and conjecture both statements in Section 2. This is a refereed source (level 5) for the rules and for other shifts. Their numerical evidence for these two residues alone is level 1. The authors already give a counterexample for remainder two. They also disprove preservation of the full game value and discuss misère play. The 2021 [preprint](https://arxiv.org/abs/2102.03528) is the same project.
2. **Partly solved in smaller dimensions.** For seven piles and k = 2, must every global P-shift add a fixed amount to Smith remoteness? Can one compute remoteness in the Moore version (one or two selected piles) on six piles? When N is even and 2D > N, which seven-pile positions have remoteness N/2? Here N is the total and D the Moore remoteness after dropping a largest pile. [Sánchez Galán and Xu, §9, 20 November 2026](https://arxiv.org/pdf/2611.27343#page=17) ask these precise questions. Their Theorem 3.1 reduces the other regions to the Moore value and gives the two candidates in this region. Section 6.3 classifies global shifts for five and six piles only. Level 3, public argument, no local formal build. [Gurvich and Naumova, 2026](https://arxiv.org/abs/2612.11129) also treat two-pile moves on at most six piles. [Their k+1 theorem](https://arxiv.org/pdf/2611.14546) requires the number of piles to exceed k by just one. None of these regimes includes question 1.

3. **No earlier classification located.** Which sorted translations preserve the winner on either six-pile class, keeping the player in that class? What if preservation is required on every position? We also ask whether the input class alone can be fixed while the output class may change, for each of the three remainders. We treat this as our own extension. The all-ones shift in six piles for three-at-a-time play is already Theorem 3 of the 2021 source, for the stronger Grundy value. Our ordered translations need only preserve whether that value is zero. The more recent five- and six-pile classification above concerns two-at-a-time play.

## What is checked here

We prove both parts of question 1 and the full classification in question 3. The [proof](PROOF.md) and the [replay](replay.py) cover normal play. The authors' six-pile counterexample is credited to them. Minimality and the infinite opening family are additional results. Question 2 is a different move rule included in this search to avoid conflating the papers.

## Scope

No competing resolution or specific objection surfaced. There was no dedicated discussion located for these two statements. The ATLAS index was unavailable during the initial check. We subsequently inspected the [ATLAS source](https://github.com/facebookresearch/atlas-lean/commit/37cc059b8c26d6e58c1cf94e3b4b7f5db2d6b2be). Its exact slow Nim classification uses k+1 piles with k selected each turn. We did not recheck every earlier theorem or unpublished work. No priority claim.

## Search log

31 December 2026 UTC. The local status lookup for “exact slow Nim” and “slow Nim” returned zero exact matches. We checked the authors' preprint records and searched the following queries including proof archives and discussions.

```text
"exact slow" "P-shift" n=6 3 "conjecture" Nim proof
"exact slow" "P-shift" 2026 2025 counterexample six piles Gurvich Boros Chikin
"0, 0, 0, 2, 2, 2" "P-shift" Nim 6 =3 solved Zenodo github proof
"More About Exact Slow" 2026 Nim "P-shifts" counterexample citing n = 6 k = 3 P positions sorted
site:mathdb.com "P-shift" exact slow 6 nim 3 conjecture
"Exact Slow Nim" 2026 "Lean" conjecture site:github.com OR site:zenodo.org OR site:mathoverflow.net
'exact slow' 3-Nim six piles 2026 periodicities P positions solution claim error Gurvich
adding two to three largest in six pile exact slow nim preserves winner github mathdb discussions P shift total divisible 3
"More about exact slow" 6,3 P shifts site:arxiv.org 2026 2025 remoteness
"More about exact slow" 3 Nim error counterexamples objection P-shift forum
"Nim" "P-shift" 6,3 proof site:zenodo.org OR site:github.com OR site:mathdb.com OR site:openreview.net
"seven piles" "P-shift" exact slow 2 Nim 2026 remoteness solution
"exact slow" "seven piles" 2026 "remoteness" 2025 solution arxiv 2611.27343
"six-pile" Moore slow 2-Nim remoteness formula seven piles P-positions 2026
"2611.27343" general reduction exact slow nim citations Galán seven piles GitHub proof error comments
"seven piles" Nim "P-shift" Lean site:github.com OR site:zenodo.org OR site:mathdb.com
site:arxiv.org seven piles slow Moore Nim strategy explicit winning positions remoteness conjecture binary code
site:github.com "2611.27343" Nim OR "Exact slow 2-Nim" solved 7 shift
"Slow Moore" Nim 6 2 six piles Sprague Grundy winning strategy outcome formula questions forum 2026
"5,3" exact slow Nim games 5 piles k=3 strategy "P-positions" formula k+2
"exact slow 3-nim" five piles "P-positions" 2026 algorithm
"slow Nim" "NIM(5,3)" exact position conjecture GM 2026 solved
"P-shifts" counterexample exact slow k-Nim 2026 5 3 github Lean conjectures
"slow k-nim" choose two or three of four piles P positions Presburger 2025 2026
"exact slow" 3-Nim "P-shifts" six sorted translations classification 2026 2025
"Exact Slow" 3-Nim "0, 0, 2, 2, 4, 4" P-shift six heaps outcome-preserving translations proof
site:github.com OR site:zenodo.org "more about exact slow" shifts sorted vectors solution 2026
"six piles" "slow 3-Nim" P position game sorted shifts problem mathdb forum error conjecture comments
"shortcut" "More about Exact Slow" adding counters largest 6 3 P-position shift "translation" on third residue error 2026 2025
"exact slow 3" "outcome-preserving" P-shift 2026 sorted translation exceptions six k 3 class
"Nim" exact slow P-shift six moves any residue adding two largest pile proof Github Zenodo Lean translation solution
"More about Exact Slow k-Nim" comments 2102.03528 error discussion classification exact 5 3 6 3 add to largest mathdb P-shift forum
```
