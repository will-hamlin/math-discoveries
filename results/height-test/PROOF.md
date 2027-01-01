# A finite test that also forces the nim-values

Fix a nonempty finite list of piles. Let $w_i$ be positive integer unit sizes. A move subtracts any one of a fixed collection of nonzero nonnegative integer vectors $u$ provided the result stays nonnegative. Assume $u_i\le Cw_i$ in every coordinate. No move means a loss. Define

$$H(x)=\min_i\left\lfloor x_i/w_i\right\rfloor.$$

**Theorem.** For any positive integer $d$, the following are equivalent.

1. Throughout the box $0\le x_i\le(C+1)w_i$, a board loses exactly when $d\mid H(x)$.
2. The same test holds on all boards.
3. The Sprague-Grundy value on every board is $H(x)\bmod d$.

If the test passes then $d\le C+1$. Even just the small-box outcomes determine what happens if an extra, independent pile is added. If a player may instead spend a whole turn removing any positive number from that pile, the losing extra size is exactly $H(x)\bmod d$.

## Proof

Assume the first condition. The box is closed under taking options. A board of height zero is losing inside the box.

**The bound on d.** At $(C+1)w$ every option has height from 1 through $C+1$. If $d>C+1$ all those options would win, making the board a loss despite its positive height below $d$.

**Clipping.** Clip each coordinate at $(C+1)w_i$. This preserves any height at most $C+1$. It also preserves the existence of a move to height zero, in both directions. On a clipped coordinate the maximum possible removal still leaves at least $w_i$. Such a coordinate can neither prevent the move nor witness height zero.

**No move keeps the predicted label.** Suppose $x\to y$ has equal remainders. Subtract $H(y)w$ from both boards. This preserves the move, since the smaller board has enough in every coordinate. The new target has height zero and the new source has height $H(x)-H(y)$, a multiple of $d$. That height is at most $C$, since the move reaches height zero. Clip the source. By the clipping observation this gives a move between two losing boards in the test box, impossible.

**Every smaller label is reachable.** Write $H(x)=qd+r$, $0\le r<d$. Given $0\le j<r$, subtract $(qd+j)w$ from $x$. The remaining height is $r-j$, strictly between zero and $d$. Clip to the box. The resulting board wins, so it has a losing option. Heights cannot increase, hence this option must have height zero. Clipping preserves the existence of such a move on the unclipped board. Restore $(qd+j)w$ on both ends of the move. Its target now has height $qd+j$, as desired.

These two facts are precisely the minimum-excluded-value rule for nim-values. Induction on the total stock gives the second condition. The reverse implication from the second to the first is immediate. The extra-pile statement also follows directly. Equality of the label and pile size is broken by every move. A larger pile can be reduced to the label, and a smaller pile can be matched by a move to its label.

## Sharpness

Use two piles with unit sizes one. For any $C\ge2$, take the moves $(j,j)$ for $1\le j<C$ and one more move $(C,C-1)$. Predict losses at heights divisible by $C+1$.

In the square through $C$, the axes lose and every other board wins. Empty the smaller pile using equal removals, except at $(C,C)$ where the extra move empties the first pile. The predicted rule therefore passes.

At $(C+1,C)$ the extra move leaves $(1,1)$. Every equal move leaves a smaller pile of size from 1 to $C-1$. Each option wins immediately, so this board loses despite height $C$. Swapping the two piles yields an immediate win. This proves the cutoff cannot be reduced even for two piles.

## Formal correspondence

[Height.lean](lean/Height.lean) defines the height, subtracting units and legal moves. [Clip.lean](lean/Clip.lean) establishes the local checks. [Whole.lean](lean/Whole.lean) gives the normal-play recursion, the finite test and the full nim-value theorem. A finite list covering every coordinate supplies the decreasing measure. [Extra.lean](lean/Extra.lean) proves the separate-pile statement from the combined move relation. [Sharp.lean](lean/Sharp.lean) proves the sharp family and the 10-versus-11 puzzle. See [replay instructions](README.md#check-it).
