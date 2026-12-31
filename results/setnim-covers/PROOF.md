# How far must a test look?

[Puzzle and code](README.md) · [Scope](STATUS.md) · [Formal statements](lean/Covers.lean)

## Statement

A move in SetNim subtracts a nonzero nonnegative integer vector whose support is contained in an allowed set. Call any such support a **face**, and include the empty set as a face. Write $P$ for the losing positions under normal play. A **circuit** is an inclusion-minimal nonface. We use the same letter for a circuit and its zero-one indicator. Let $S$ be the set of finite sums of circuits, including zero, and let $r$ be the largest circuit size, or zero if none exist.

A nonzero binary vector $z$ is **invariant** if $x+z\in P$ exactly when $x\in P$. Iteration gives the same equivalence for all integer multiples that keep the coordinates nonnegative.

**Theorem.** The following conditions are equivalent.

1. The losing positions are exactly the nonnegative integer sums of invariant vectors.
2. Losing positions are closed under addition.
3. Every member of $S$ with all coordinates at most $r$ loses.
4. No move between members of $S$ starts at a position with all coordinates at most $r$.
5. For each circuit $F$ and each inclusion-minimal cover of $F$ by other circuits, the sum of that cover minus $F$ belongs to $S$.

In this case $P=S$ and the invariant vectors are precisely the nonzero binary members of $S$. Equivalently, their supports are disjoint unions of circuits. The bound $r$ is best possible for every $r\ge 2$.

## Proof

Every circuit loses. A move from it leaves a nonempty proper subset of its support, which the opponent can empty in one move. Conversely any position can be reduced algebraically by peeling off a circuit contained in its support, repeatedly, until what remains has a face as support. This terminates since the total falls. We have written

$$
x=w+d,\qquad w\in S,\qquad \operatorname{supp}(d)\ \text{a face}.
$$

If $x$ is outside $S$, then $d$ is nonzero, giving a legal move to $w$. Peeling itself is just a calculation. The legal move removes the final residue.

Clearly 1 implies 2. Since all circuits lose, 2 implies 3. Since no loss can move to another loss, 3 implies 4.

**Why the small box suffices.** Consider a circuit $F$ covered by an inclusion-minimal subfamily of other circuits. Each member has a point of $F$ covered by no other member. Thus the cover uses at most $|F|$ circuits. Their sum $u$ has every coordinate at most $|F|\le r$. Peel $u-F=w+d$ as above. If $d\ne0$, then $u$ can move to $F+w$. Both are in $S$ and the start is in the box. Condition 4 excludes this, proving 5.

**Cancellation.** Suppose 5 holds and $x\in S$ dominates a circuit $F$ coordinatewise. Choose a representation of $x$ as a sum of circuits. If it uses $F$, delete that summand. Otherwise the summands cover $F$, so retain a minimal subcover. Their sum minus $F$ belongs to $S$ by 5. Restoring all unselected summands gives $x-F\in S$. Repetition now gives

$$
x,y\in S,\quad x\ge y\quad\Longrightarrow\quad x-y\in S.
$$

A legal move from $x\in S$ to $y\in S$ would have a nonzero difference in $S$ supported on a face. This is impossible, since every nonzero sum contains a circuit. As every outsider has a move into $S$, induction on the total gives $P=S$. Adding any circuit preserves membership in $S$ in both directions by addition and cancellation. Therefore each circuit is invariant. Every sum of invariant vectors loses by iterating the definition from zero. This proves 1. The same addition and cancellation argument applied to a binary sum proves the stated list of all invariants.

**A smaller algorithm.** For condition 5, any order of peeling will do. A nonempty residue displays the forbidden move of condition 4, regardless of whether another order succeeds. Empty residues for every minimal cover give condition 5. Repetitions are unnecessary in a minimal cover. The [program](classify.py) discards disjoint sets, tests minimality by private points and peels each circuit as many times as possible in a single pass. Once a circuit ceases to fit it cannot fit at any later step.

**Coefficient convention.** If nonnegative real coefficients are allowed with integer-valued outcomes, the answer stays the same. Equality with that set still implies addition closure. Conversely assume 5. Any integer vector in the cone of the circuits has a nonnegative rational representation. To see this, take a representation of smallest support. A linear dependence lets one perturb the coefficients until one vanishes, so the supporting columns are independent. Solving the resulting integer linear system gives rational coefficients. Clear denominators to obtain $kx\in S$ with $k>0$. Peel $x=w+d$ and subtract $kw$ from $kx$. Cancellation forces $kd\in S$, hence $d=0$. The same applies to invariant generators since these are sums of circuits. This extension is on paper.

## Sharpness

For $r\ge3$ take $2r+1$ piles named $p_i,q_i$ for $1\le i\le r$, and $h$. Take the circuits

$$
F=\{p_1,\ldots,p_r\},\qquad G_i=\{p_i,q_i,h\}.
$$

The sum of all $G_i$ can move to $F$ by clearing every $q_i$ and $h$. Its height is $r$. We show every smaller box passes.

A sum with $a$ copies of $F$ and $b_i$ copies of $G_i$ has coordinates

$$
x(p_i)=a+b_i,\qquad x(q_i)=b_i,\qquad x(h)=\sum_i b_i.
$$

Suppose a move lands on another sum with parameters $c,d_i$. Then $b_i\ge d_i$ throughout. If $a>c$ the move touches all of $F$. If $a=c$ some $b_i>d_i$ and the move touches all of $G_i$. Both are illegal. If $a<c$, then $a+b_i\ge c+d_i$ forces every $b_i\ge1$, so the hub started at height at least $r$.

For $r=2$ take three independent piles. The circuits are the three pairs. In the binary box the only sums are zero and those pairs, with no legal move between them. At height two, $(2,1,1)$ is a sum of two pairs and can move to $(0,1,1)$.

Inside any smaller box the absence of moves between sums actually gives $P=S$ there. Peeling produces a reply within the box, and moves never leave it. Thus even exact play on all those smaller positions misses the failure.

## Formal proof

The formal route goes directly from 4 to cancellation. [`select_cover`](lean/Covers.lean) extracts enough summands to cover a demand $F$ while bounding every coordinate by the sum of that demand. [`bounded_moves` and `bounded_play`](lean/Covers.lean) establish the two versions of the bound. [`box_equivalence`](lean/Covers.lean) justifies the local conclusion, and [`Sharp.sharp`](lean/Sharp.lean) gives the family for $r\ge3$.
