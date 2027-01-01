# Longest games on a shared root

Number the boxes from zero, with values $1,2,3,5,8,\ldots$. The root at zero is shared. A move chooses one branch, on which it applies an ordinary Fibonacci move. The root split $S_0$ sends two units to a 2. For $j\ge1$, $S_j$ turns two coins at $j$ into one at $j+1$ and one at $\max(0,j-2)$. The combine $C_j$, $j\ge1$, takes one each at $j-1,j$ and gives one at $j+1$. Thus $S_0$ denotes the source's $C_1$. All other box indices are shifted down by one as well.

**Projection** sums the counts at each positive box over the branches and retains the shared root once. Any legal play projects to a legal ordinary play. It might stop early, but it cannot exceed the ordinary maximum. Every ordinary play lifts by choosing a fixed branch. Therefore the maxima from $n$ units agree, and a legal labeled play is longest exactly when its projection is longest. The [single-board theorem](../zeckendorf/PROOF.md) gives uniqueness of all aggregate move counts.

In what follows, call a continuation *optimal* if its projection has maximum possible length from the projected board. Every suffix of such a continuation has this property. This is a stronger hypothesis than local maximality among the available labeled plays from a partially filled board.

## Bringing splits forward

In a longest ordinary play a combine cannot be the first consumer of a box that already has two coins. This is the [split exchange](../zeckendorf/PROOF.md#the-exchange-for-a-split). It applies at every position.

Consequently a currently legal labeled split can be moved to the front. At a positive box, take the first later move consuming there on that branch. It must exist, since a projected longest play ends with digits at most one. It must be a split by the preceding observation. Earlier moves keep that split legal and remain legal after it, so interchange the order. At the shared root choose the label of the first later root consumption, which must likewise be a split. This retains every original label.

Call a board **clear** if each individual box, including the root, has at most one coin. A projected box might still have coins from several branches.

## Clear implies stable for the projection

Suppose a clear board has an optimal continuation. We claim its projection has all digits at most one. Induct on the length of the continuation. With no moves remaining this holds by ordinary terminality. Otherwise its first move is a combine $C_j$ on some branch $b$.

Starting at $j-1,j$, let the occupied run on $b$ end at $t$. Bring successive splits to the front of the remaining play until the prefix is

$$ C_j,S_{j+1},\ldots,S_t, $$

all on $b$. As a change vector this equals $C_t$, since $S_i=C_i-C_{i-1}$ for $i\ge2$. Thus the new board is clear again. Its projection is stable by induction.

No projected digit in the original range $j-1,\ldots,t$ can have exceeded one. To prove this, suppose there was a duplicate at $i$ in that range. At $j-1$ or $j$ this contradicts the split exchange directly. If $i>j$, then in the projected play $S_i$ remains available immediately after $C_j$. Bring it to that spot and then commute it ahead of $C_j$. This is legal because it consumes at neither input of $C_j$. The new continuation still begins with $C_j$, but a duplicate has been created at $i-2$, which was occupied. Repeat until reaching an input of $C_j$. This is impossible.

The only projected digits reduced by the prefix are $t-1,t$. The other original digits are bounded by their new values. This proves the claim.

Now bring legal labeled splits to the front as long as possible. Their endpoint is clear, hence has stable projection. Projecting the split phase therefore gives a complete ordinary split phase, whose end is the unique lazy expansion. This proves factorization with all labels preserved.

## The colors of the lazy board

Use the branch of a coin as its color. We need three observations.

**1. Adjacent occupied positive boxes on a clear board with an optimal continuation have the same color.** Induct again using the preceding prefix. All boxes from $j-1$ through $t$ are on $b$. The next projected digit $t+1$ was empty since it received a coin and the resulting projection is stable. If $j\ge2$, $j-2$ was empty too. Otherwise $C_{j-1},S_j$ in the projection would do the work of $C_j$ in two turns. Thus this run is separated from every other run. All other adjacent pairs survive to the next clear board, where induction applies.

**2. A root coin can force agreement across a gap.** Suppose the four lowest digits are $1,1,0,1$. We can bring $C_1$ on the color of the 2 to the front. Indeed, if the first combine is farther right, it must have index at least 4. The two candidate windows cannot overlap or touch, by the [stable-board exchange](../zeckendorf/PROOF.md#the-exchange-for-a-stable-board). Use the same prefix of one combine and its following splits as above. It leaves boxes 0 and 1 available and uses neither of them. Induct on the shorter continuation to bring $C_1$ to its front, then commute it past this prefix. In particular the 2 is consumed on its original branch. Playing $C_1$ creates a 3 beside the 5 on another clear board. Observation 1 now requires the 2 and the 5 to have had the same color.

**3. Within a single branch during the split phase there cannot be three consecutive empty positive boxes below an occupied box.** This holds initially. A split at $j$ which empties a box in such a triple immediately refills part of the triple. If $j$ is either of the first two slots, $j+1$ lies inside. If $j$ is the last, $j-2$ lies inside. A new highest coin rises by just one index, so any previously empty triple it might newly overtop would have contained its source. The root move adds a coin at box 1 and causes no exception.

Pick a branch $p$ with a high coin, meaning one at index at least 2, on the lazy board. All high coins have this color. Indeed, for high coins at $u<v$ of distinct colors, the branch of the higher coin has a coin at one of $u-1,u,u+1$ by Observation 3 or by $v=u+1$. The middle choice violates projected stability and either neighbor contradicts Observation 1.

The only possible extra color is therefore a lone 2. If it occurs, the 3 must be absent by Observation 1. The branch with the high coin must have a 5 by Observation 3 applied to boxes 1 through 3. By Observation 2 there is no root coin. The four low digits must be $0,1,0,1$.

## From the board to the entire play

In the split phase the highest occupied index on each branch never decreases. An empty branch at its end never received a coin. A branch ending with only a 2 received precisely one root move and made no later moves in this phase. If there is no high coin at all, take the branch of the 2 as the main branch, choosing any branch if the board has only the root.

In the remaining optimal continuation, every combine from a clear board is on the main branch. Any lone 2 elsewhere lacks its root partner. The prefix through the next clear board consists of moves on the combining branch only. Its net effect $C_t$ never increases the root count. So a lone 2 elsewhere still lacks a partner. Inducting on the shorter suffix proves the result. The permutations used above retained move labels, so the constraint holds for the original order too.

## Realizing the exception

Suppose the lazy expansion starts with $0,1,0,1$. Take a longest ordinary play beginning with a complete split phase. Its last $S_0$ is followed by no $S_1$ in that phase. Otherwise a new coin would enter box 2 and must later leave by $S_2$, since that box ends empty. But $S_2$ returns a unit to the root, which ends empty and can only be emptied by another $S_0$.

No subsequent move in the optimal second phase needs box 1 either. At a stable board with boxes 0 and 2 empty the first possible combine is at index at least 4. The prefix through the next stable board uses no low box as input and has the effect of a combine at index at least 4, so boxes 0 and 2 stay empty. Induct on the remaining length. Hence we can place just the last $S_0$ of the first phase on a different branch, leaving all other labels unchanged. All moves stay legal.

For $n\ge2$ the monochromatic choices give $m$ distinct labeled move multisets. In the exceptional case the main branch is determined by any higher split, and the second branch by the exceptional $S_0$. All $m(m-1)$ ordered distinct branch pairs work. Even the labeled combining counts alone distinguish the choices. Before the first coin at index 3 appears in the lazy phase, two coins at 2 have to be built from four coins at 1. So there are at least four root moves, and the main branch has a strict majority of them. The total number of labeled combining vectors is thus $m^2$ in this case.
