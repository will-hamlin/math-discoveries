# When the finite search works

[Byrnes, Lemma 10](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=13) suggests trying finite descriptions and checking the recursion symbolically. Here is a sufficient hypothesis for that step. This is a written argument using the published periodicity theorem. It is separate from the Lean proof of the obstruction.

**Proposition.** Suppose the comparisons within and between the two indexed chains and the finite set $A$ are given by first-order formulas in a fixed decidable expansion of $(\mathbb N,0,1,+,<)$. The finite elements can be named individually. For every input satisfying the two-chain hypotheses and every $k$, one can compute a finite description of $f_{A,k}$ in the sense of §5 of the paper. In the periodic case one can also compute the least positive period and its earliest start.

An example is [Presburger arithmetic](https://www.cs.cornell.edu/info/people/halpern/papers/presburger.pdf#page=2) itself. It allows Boolean operations, quantifiers, addition, order and congruence to a fixed residue modulo a fixed positive integer. No running-time estimate is intended.

## Represent all options

Use labels $(B,m,n)$ for every subset $B\subseteq A$. They denote the restriction of $B\cup C\cup D$ left after deleting the upward cones at $c_{m+1}$ and $d_{n+1}$. Membership in the resulting finite position is first-order definable. A quantified point is handled by two cases with natural-number indices and finitely many individual cases for $A$.

For any two labels the statement that the second is an option of the first is definable. Ask for a point $z$ in the first position such that, for every point $x$, membership in the second is equivalent to membership in the first together with $x\not\ge z$.

Every move has a label of this form. Intersect the old segments on each chain with the complement of the upper cone of $z$. Each intersection is still an initial segment. Use their new lengths as indices and let $B'$ be the surviving finite points. Applying the two new cuts removes no surviving point, since every predecessor on either chain of a surviving point must also survive. Several labels may describe the same position, which causes no problem.

## Verify a proposed answer

For each $B\subseteq A$ and $0\le j\le k$, guess a finite description of the partial function $f_{B,j}$. The three cases in [§5](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=13) give a finite table followed by no entries, a constant, or a periodically repeating offset. These are first-order descriptions of the graph $T_{B,j}(m,n)$. For example, in a tail of period $p$ the pairs are the union of finitely many sequences

$$
(m_r+p t,\ n_r+p t),\qquad t\in\mathbb N,
$$

one for each residue. Here $p$ is a numeral in the candidate, so $pt$ is repeated addition.

Let $E_j(P)$ say there is an option $Q$ of the labelled position $P$ whose proposed graph contains it at level $j$. For each $j\le k$ and all labels check the equivalence

$$
T_j(P)\ \iff\ \neg E_j(P)\ \land\ \bigwedge_{i<j} E_i(P).
$$

This is a finite list of first-order sentences and we can decide every one. It checks exactly the least-missing-value recursion. Induction on the number of points remaining proves that every accepted table is correct, even if there are several labels per board. There is no circular assumption about the accuracy of the lower levels.

Enumerate the tuples of finite descriptions in order of total encoding length. By the qualitative theorem and the classification in §5 there exists a correct tuple. It passes the test, so the search halts.

## Minimize the parameters

For the periodic case, the graph $T$ is now known. For each candidate positive $p$ decide

$$
\exists b\ \forall m\ge b,\qquad
(\exists n,\ T(m,n))\ \land\
\bigl(\forall n,\ T(m,n)\iff T(m+p,n+p)\bigr).
$$

In increasing order, the first successful $p$ is the least eventual period. Search the starts $b$ in turn for that period. Both searches halt. The first conjunct ensures that the offset is defined everywhere from the chosen start.

In the [negative example](PROOF.md), every individual order is itself definable even by very simple inequalities. The missing information is **which formula** describes the comparison program. An effective translation for all the programs in that family would contradict the impossibility theorem.
