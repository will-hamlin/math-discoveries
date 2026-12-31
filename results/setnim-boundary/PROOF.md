# Invariance from one-pile deletions

[Summary](README.md) · [Original question](https://arxiv.org/pdf/2604.02587v1#page=29) · [Lean statements](lean/Layers.lean)

Fix a game on $n\ge1$ piles. A **face** is any subset of an allowed move set. The empty set is a face, but a move must change something. A position is losing if and only if none of its options loses. Write $P$ for the set of losses and $\mathbf1$ for the all-ones vector. An invariant is a nonzero binary vector $z$ with $x+z\in P\iff x\in P$ for all positions $x$. Repeating the equivalence handles all integer translates that stay nonnegative.

Let $B$ be the losses with at least one zero. These are known from the $n$ proper deletions since a pile at zero can never change again. Conversely a loss in a deletion, padded by its zero, lies in $B$.

## Existence

**Theorem 1.** The vector $\mathbf1$ is invariant if and only if

$$
\text{there is no move } b+t\mathbf1\longrightarrow c
\quad(b,c\in B,\ t\ge1).
$$

Necessity follows since one loss cannot move to another. For sufficiency propose the losing set

$$
L=\{b+t\mathbf1:b\in B,\ t\ge0\}.
$$

It has no internal move. Indeed, if a move takes $b+t\mathbf1$ to $c+s\mathbf1$, the minimum pile cannot increase, so $t\ge s$. Cancel $s$ from both positions. The same nonzero reduction remains legal. Equal levels contradict $b,c\in B$, and unequal levels violate the hypothesis.

Every position outside $L$ has a move into $L$. Subtract its minimum from every pile to obtain a boundary position. This position is outside $B$, so a move takes it to a loss. A zero pile stays zero, so the destination is in $B$. Restore the common minimum to both ends of the move. This gives the desired move. Thus $L=P$ by induction on the total, and membership depends only on the normalized boundary position. This proves invariance.

**Eliminating the lift.** If the full set is a face, the all-ones position can move to zero. Otherwise a move must leave some pile fixed. For $b\ne c$ this forces $t=\max_i(c_i-b_i)$ and the changed piles are exactly those where the difference is smaller. This maximum cannot be negative since $b$ has a zero. When it is zero the changed set is automatically forbidden, or $b$ could move to $c$. Equal positions require the full set for a positive lift. This gives exactly the first test in the [summary](README.md).

## Uniqueness

**Theorem 2.** Assume $\mathbf1$ is invariant. For a nonconstant binary vector $z$, color pile $i$ by $z_i$. Then $z$ is invariant exactly when every deletion allows translation by the indicator of the color opposite its deleted pile.

If $z$ is invariant, so is $w=\mathbf1-z$, since

$$
x+w\in P\iff x+w+z\in P\iff x\in P.
$$

For each deletion the one of $z,w$ that vanishes on the deleted pile therefore works.

Conversely, we can subtract the common minimum before testing $x$ against $x+z$, by invariance of $\mathbf1$. Write $b$ for the resulting first position, with a zero somewhere.

* If $b_i=z_i=0$ for some $i$, use the deletion of $i$ to compare $b$ with $b+z$.
* Otherwise every zero of $b$ is on the support of $z$. Choose such an $i$. Then $b\ge w$ and the deletion of $i$ compares $b-w$ with $b$. Adding $\mathbf1$ to $b-w$ gives $b+z$, preserving the outcome.

Thus $z$ is invariant. Excluding all nonconstant colorings completes the answer to Open Problem 2.

This is a reduction in the number of piles. With descriptions of all deletion losses in Presburger arithmetic it also gives a finite decision method. The potential move in Theorem 1 is an existential formula using the two deletion descriptions, integer addition, coordinate comparisons, and a finite disjunction over faces. For Theorem 2 try each of finitely many colorings and ask in each deletion whether the two memberships can differ. Presburger decidability applies to each formula. General deletion games need not come with such descriptions.

## Additive deletions

Suppose losing positions are closed under addition in every deletion. This can be [decided from the moves](../setnim-covers/PROOF.md).

First, translation by any losing position $v$ in a deletion preserves the winner there. Addition gives the forward implication. From a winning position take a move to a loss, and add $v$ to both ends. The lifted move still wins.

Suppose $\mathbf1$ is invariant. For every binary loss $z$, the complement $w=\mathbf1-z$ loses. Otherwise take a move $w\to y$ to a loss. At any changed pile $i$, both $y_i$ and $z_i$ vanish. By additivity in deletion $i$, $y+z$ loses. But $\mathbf1$ moves to $y+z$, a contradiction.

Consequently any nonconstant binary loss passes the coloring test. In particular every proper minimal nonface gives another invariant, because its indicator loses. In fact all the minimal nonfaces are invariant, so their sums give the whole losing set by peeling as in the [preceding proof](../setnim-covers/PROOF.md).

There is therefore just one nonzero invariant only if the full set is the only minimal nonface. In that game a move always leaves a pile unchanged. Equal positions cannot move to each other, and any unequal position can be leveled down to its minimum in one move. The losses are exactly the constant vectors, proving the converse as well.

## The pentagon

Place five piles on a cycle and allow moves within any edge. A deletion is a path on four piles. In path order $(a,b,c,d)$ the losses satisfy

$$
(b=0,\ a=c+d)\qquad\text{or}\qquad(c=0,\ d=a+b).
$$

With $b=0$ this is two-pile Nim played on $a$ and the total $c+d$. The other case is symmetric. If both middle piles are positive, reverse the path if needed to have $a\ge d$. For $a\le c+d$ reduce $b,c$ to $0,a-d$. For $a>c+d$ reduce $a,b$ to $c+d,0$. Both choices reach a loss. The two losses $(1,0,1,0)$ and $(0,1,0,1)$ sum to a win, so these deletions are not additive.

Every boundary loss of the pentagon thus has the cyclic form $(u+v,0,u,v,0)$. Its zeros include two nonneighbors. No strictly positive position can move to it, so Theorem 1 applies. This recovers the known pentagon formula after adding a common minimum.

In the four-pile path the only nonzero binary losses are the three nonadjacent pairs. The two pairs used above cannot be invariant since their sum wins. Adding one to the two path endpoints preserves both displayed equations, so this is the sole invariant. A passing coloring on the pentagon must therefore give each vertex the same color as both of its nonneighbors. Those pairs themselves form a connected cycle, forcing a constant coloring. Theorem 2 proves uniqueness.

**More piles.** Replace each pentagon vertex by a nonempty block. A move is legal if the set of blocks in which every pile was changed is contained in an edge of the pentagon. The move must still change at least one pile. The losses are exactly the positions constant within each block whose five common values lose on the pentagon. This is the repeated substitution of [Ehrenborg and Steingrímsson, Corollary 6.11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v3i1r9/pdf#page=22). Indeed, moves between block-constant positions project to pentagon moves. For a position outside the proposed losses take the minimum in each block. If these minima win, make a winning move on them. Otherwise keep them. Lower each block to the resulting level. This changes every pile of a block only where its minimum was lowered, and changes something overall. Thus it reaches a proposed loss legally.

An invariant must itself be a loss, so it is constant on each block. Its projection is an invariant on the pentagon. Conversely a block-constant lift of an invariant preserves membership, since within-block equalities do not change. This produces examples of uniqueness at every size from five upwards.

## Verification boundary

The formal theorems [`all_ones` and `uniqueness`](lean/Layers.lean) use the positive-lift version of Theorem 1. [`additive_lift` and `additive_deletions`](lean/Deletions.lean) cover the additive case. Eliminating the lift, the decision consequence and the examples are on paper.
