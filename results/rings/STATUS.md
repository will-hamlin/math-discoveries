# LinkStones on matched complete graphs in a ring

Status on 29 December 2026 UTC. In the game of Oginuma and Shinoda an opening takes one vertex, each later move takes any nonempty subset of the empty neighbors of the old occupied set, and the last move wins. Join $n$ copies of the same $K_m$ in a cycle, matching equal labels. All statements are for unbounded $n\ge3$ at each integer capacity $m\ge1$. With loops and duplicate edges ignored we also check $n=1,2$.

1. Does every fixed $m$ have an eventually periodic initial winner, with a computable period? **Partly solved.** Capacities 1 and 2 occur in the authors' Theorem 2. At 3 their [Theorem 9](https://arxiv.org/pdf/2612.31793v1#page=7) announces period 22, with a proof outline. We found no answer for the full family.
2. Can one characterize every position after the opening and give a winning move where one exists, for arbitrary $m$ and $n$? **No general solution found.** The authors' proof outline works with a list of nine cases at $m=3$. Our question is about all capacities.
3. Can one determine exact minimal periods, including any exceptional initial lengths, for $m\ge4$? **No general solution found.** We use the smaller examples only as consistency checks, without claiming those winners.

The primary source is Oginuma and Shinoda, [*A New Combinatorial Game, LinkStones*](https://arxiv.org/pdf/2612.31793v1), 19 December 2026, level 2 preprint, level 1 proof outline for Theorem 9. For the cycle with two sites across the first player wins at lengths congruent to 2, 5 or 8 modulo 10. The three-site torus has opening wins at 3, 4, 7, 11, 13, 17 and 20 modulo 22. In these cases all opening vertices are equivalent. A four-site room in this question is a complete graph and differs from a four-cycle.

The records, citation checks and other classes appear in the [joint search](../cube-six/STATUS.md), [periodic-board check and product search](../columns/STATUS.md). [Eucaristo's list](https://github.com/Matthew-Eucaristo/math-problems/blob/063d294b80f75ea8e76d2dfff05e90410760179d/docs/records.json) quotes the abstract on toroidal boards. Its entries for this game concern other questions. Split-graph, block-graph and substitution results have different hypotheses. No conflicting record, standing objection or later claim for the general problem was found. We did not rebuild proofs for different families. Citation indexes can omit recent work. No priority claim.

Additional searches on 29 December 2026 UTC, first local indexes, then GitHub code and web search.

```text
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones torus"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones periodic"
python skills/check-if-solved/scripts/status_lookup.py search "LinkStones cycle"
LinkStones torus
LinkStones Oginuma periodic
LinkStones toroidal Shinoda
"LinkStones" toroidal complete graph cartesian product cycle K4 "period" 2026 2025
"LinkStones" "period 22" torus clique products proven strategy cyclic columns 4xn 2026 solver
"LinkStones" strong solution cycle of cliques graph matched rows complete graph endpoint algorithm K_m C_n 2025 2026
"LinkStones" 周期 22 トーラス 4行 完全グラフ サイクル 直積 循環
"LinkStones" toroidal "proof" Lean 2612.31793 complete graph products GitHub Zenodo errors comment
"LinkStones" 2612.31793 products toroidal site:github.com OR site:zenodo.org OR site:mathoverflow.net
"LinkStones" perfect graphs torus 22 claim counterexample solution error gap withdrawn 2026
```
