# What every extra letter does

Take a blank card, a spare coin, and $m\ge1$ labeled cards. Number the letters and the labeled cards from zero. Card 0 says A. Card $i>0$ names letters $i-1$ and $i$. Each letter has one hidden, blank bonus. Write an additional, previously absent letter $j$ on card $t$. The blank stays blank. A separate pile balances a deck if the player to move loses when allowed to reduce that pile as an alternative to taking cards.

## Winners and all their first moves

Use [the erasure test](PROOF.md). An earlier extra letter has already been erased when we get to its card. A later extra letter stops erasure just before its card. Indeed the remaining suffix is protected. Each card meeting it contains at least two of its letters. Thus the erasure count is

$$
D=\begin{cases}
t & t<j,\\
m & \text{otherwise, including the original deck}.
\end{cases}
$$

With one coin and the one blank card, $D$ even means every starting move loses. When $D$ is odd, exactly one wins. Take the blank and A together. The A card is then the only singleton. There are $2^{m+1}-1$ nonempty card selections and one separate coin move.

A change flips the winner if and only if $t<j$ and $t$ and $m$ have different parities. Out of $(m-1)^2$ legal edits there are $k(k-1)$ flips for $m=2k$ and $k(k+1)$ for $m=2k+1$. These are the sums of $m-1-t$ over the indicated indices. For nine letters the sum is $8+6+4+2=20$. See [Suffix](lean/Suffix.lean), [FirstMove](lean/FirstMove.lean), [CountMoves](lean/CountMoves.lean) and [AddLetter](lean/AddLetter.lean).

## All pile sizes for a later extra letter

Here is the stronger result. The following table has a written proof below. The Lean files above cover the one-coin conclusion for every size. [Original](lean/Original.lean) checks the complete unedited value and both featured decks.

| Condition when $t<j$ | Balancing pile |
|---|---:|
| $t$ even | 1 |
| $t$ odd and $t\ge3$ | 2 |
| $t=1$ and $m=3$ | 2 |
| $t=1$, $m\ge4$ and $3$ divides $m$ | 4 |
| $t=1$, $m\ge4$ and $3$ does not divide $m$ | 3 |

Earlier extra letters leave a completely erasable deck. The unedited value for $m\ge2$ is one if $m$ is even and two if $m$ is odd. For $m=1$ it is three.

For $m=9$, the seven edits on AB change the balancing pile from two to four. Twenty edits change it to one. The remaining 37 keep it at two. [Two programs](README.md#reproduce-the-counts) agree on every entry in the [chart](edits.png).

### What happens after touching the suffix

Before any letter of the protected suffix is exposed, the remaining prefix is still erasable from the left, skipping bonuses already exposed. No missing card can name any still hidden bonus. The suffix has $c=m-t\ge2$ letters and its consecutive pairs connect it into a path. A protected subset that contains one letter of the suffix must contain its neighbors along the path. Hence the suffix is the only nonempty protected subset, and revealing even one of its letters leaves a completely erasable position. Such a move must reveal at least two letters.

Write $s$ for the number of prefix letters still hidden and $F$ for the free count. In this paragraph and below, take a move that exposes $d$ bonuses in a position with $H=c+s$ hidden. It leaves at least $d$ free. If it touches the suffix and $H\ge3$, its new value is at least three. Indeed the maximum branch of the [complete formula](PROOF.md) gives at least $H$, and its other branch gives at least $T_2=3$.

Without touching the suffix we can expose any $d\le s$ prefix letters **in erasure order**, sweeping up all labels supported on them. This leaves $d$ free plus any old free cards we keep. We only need this construction for positive $d$.

### Two useful observations

1. With $F=2$ and $s$ odd, the value exceeds two. Remove one free card. The resulting position has one free card and an odd erasure count, so its value exceeds one. Removing a free card strictly lowers the value.
2. With $s=0$ and $F=2$, the value is two if $c\ge3$. Taking only free cards gives zero and one. Touching the suffix gives at least three. If $c=2$ instead, the value exceeds two. Taking all visible cards exposes both bonuses and leaves precisely two free cards, with nothing hidden.

When $s=1$, $c=2$ and $F=1$, the value is two. Parity rules out zero and one. A move touching the suffix cannot reach two. Revealing just the prefix leaves $s=0$ and one, two or more free cards. These have value one, greater than two, or at least three respectively. Taking only the free card leaves zero.

### Longer odd prefixes

We prove by induction that every odd $s\ge3$ with $F=1$ has value two. Parity excludes zero and one. A move touching the suffix cannot reach two, and revealing three or more bonuses leaves at least three free. Taking the free card alone leaves zero. Revealing two prefix letters leaves an odd prefix with at least two free cards, ruled out by observation 1 and the free-card bound.

Revealing one prefix letter leaves an even prefix of size $u=s-1\ge2$. If there is one free card, the value is one. More than two free cards preclude two. With two free cards, show a move **to** two, which rules out value two at this position.

* If $u\ge4$, expose one prefix letter and leave one free card. Apply the induction hypothesis at $u-1$.
* If $u=2$ and $c\ge3$, expose both prefix letters and leave two free cards. Apply observation 2.
* If $u=2$ and $c=2$, expose just one prefix letter and leave one free card. Apply the three-letter case above.

Thus no option has value two, as required.

### Why AB is exceptional

Suppose $t=1$ and $m\ge4$, so $c\ge3$. The only way to reveal A alone is to take the A card, optionally with the blank. After this move the free count is two or one, giving values two or one. Taking the blank alone gives zero.

A move touching the suffix that leaves at least three free cards has value at least $\min(m,6)$. If it leaves exactly two free cards, it exposed exactly two letters. This is possible by taking a consecutive pair in the suffix and every other card supported on that pair, including the blank. The completely erasable child now has $m-2$ hidden and two free cards.

For $m=4,5$ its value is at least $m$, so the first missing number is three. For $m\ge6$ the child has value $3+((m-6)\bmod3)$. Every move touching the suffix and leaving two free cards gives this same value. Thus three is reachable precisely for multiples of three, in which case four is missing. This completes the table.
