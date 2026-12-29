# The erasing rule and the value of an erasable deck

Start with a finite family of face-up cards. A label is a set of bonuses. Take any nonempty collection of face-up cards and turn up the still hidden bonuses named on them. Each bonus exists once. It is a blank card and can be taken starting next turn. A card with no hidden bonus left on its label is **free**. In the analysis, delete the names of revealed bonuses from the labels. Cards remain distinct even when the labels agree.

This describes any position after the opening in LinkStones in which no two hidden vertices are adjacent. A hidden vertex is vacant with no occupied neighbor. A ready vertex is vacant with an occupied neighbor. Playable cards are the ready vertices and each names its hidden neighbors. This property persists. To realize a deck as a graph, mark a hub joined to each original card, and join each card to its bonuses. We may assume every hidden bonus is named. An unreachable bonus can be dropped.

Use $F$ for the number of free cards, $H$ for hidden bonuses and $N$ for all cards left, including hidden ones. The game value $g$ is the first missing nonnegative integer among the values after one move.

## Why coins measure value

Allow either a card move or a reduction of a separate pile of coins by any positive amount. The player to move loses exactly when the pile equals $g$. From equality, either move breaks equality. With too many coins, take the surplus. With too few, the definition of first missing number supplies a card move to equality. Induct on the total number of cards and coins. See [CoinPile](lean/CoinPile.lean).

Removing one or more free cards alone strictly lowers the value. Every reply could already have been made in the same turn as that removal, so the option values at the child form a subset of the old option values. The two values must differ. In particular $F\le g\le N$ by repeated single removals and the bound on play length. See [Front](../tree-values/lean/Front.lean).

## One coin, with no conditions on the labels

On scratch paper choose a label of size one. Erase its only letter everywhere. Repeat, ignoring empty labels, until stuck. Let $D$ be the number erased.

* The value is **zero** exactly when $F=0$.
* The value is **one** exactly when $F=1$ and $D$ is even.
* With one coin, if $F=0$, taking the coin wins. If $F>1$ and $D$ is even, any removal of exactly $F-1$ free cards wins.
* If $D$ is odd, each letter appearing alone on some label gives one winning move. Take all free cards **and every card** whose remaining label consists of just that letter. These are all the additional winners, including when $F=0$.

A queue finds $D$ in linear work in the number of cards, bonuses and incidences, with constant-time updates per incidence. Each label enters the queue at most once as its size falls to one. Recheck its size before processing. The code in [cards.py](cards.py) uses hash tables.

## Why erasure is well defined

The proof also works with a positive integer $r$ in place of one. Require every hidden bonus to have at least $r$ copies, counting itself, named on exactly the same cards. Individual copies become separate free cards when exposed. No condition is needed at $r=1$. Erase the entire remaining label of any card naming exactly $r$ hidden bonuses. Now $D$ counts erasure **steps**.

Call a subset of hidden bonuses protected if every card names either none of it or more than $r$ of it. Unions of protected sets are protected. No erasure can remove the first member of a protected set. When erasures stop, the remainder itself is protected, since every positive label still has at least $r$ elements. Thus the remainder is the union of all protected sets, called the **core**. If its size is $C$, then $rD=H-C$.

Any actual move exposing exactly $r$ bonuses leaves the same core and lowers $D$ by one. A move exposing none preserves both. Cards taken in a turn name no remaining hidden bonuses, so discarding those cards cannot change the test. See [Locks](lean/Locks.lean), [Core](lean/Core.lean) and [Sweep](lean/Sweep.lean).

## All winning moves against a pile of r coins

Under the copy condition,

$$
F<r\ \Longrightarrow\ g=F,\qquad
g=r\ \Longleftrightarrow\ F=r\text{ and }D\text{ is even}.
$$

Every move with a reveal makes at least $r$ new free cards. If $F<r$, only free removals can reach values below $r$. They give precisely $0$ through $F-1$ by induction. When $F=r$, these removals again reach all lower values. To reach value $r$ itself, a turn must reveal exactly $r$ cards and leave exactly those $r$ free. If $U$ is the newly revealed set, one must take **every** visible card with remaining label contained in $U$, including every free card. Otherwise another free card would remain. Conversely any current size-$r$ label $U$ permits precisely this move. Such a label exists exactly when $D>0$. The new count is $D-1$. Induction gives the stated parity. For $F>r$ use $g\ge F$.

Consequently the complete list of winning moves against $r$ coins is as follows. Apply every applicable row.

| Condition | Turn |
|---|---|
| $F<r$ | Remove $r-F$ coins. |
| $F>r$ and $D$ even | Remove any $F-r$ free cards. |
| $D$ odd | For each distinct size-$r$ label $U$, take every face-up card whose remaining label is contained in $U$. |

Different sets $U$ reveal different bonuses. With fewer than $r$ coins the value test below $r$ suffices. See [Parity](lean/Parity.lean) and [Strategy](lean/Strategy.lean).

## The complete value when every bonus erases

First take $r=1$. Let $T_j=j(j+1)/2$. If the core is empty, the exact value is

$$
g =
\begin{cases}
N & H\le T_F,\\
T_F+((H-1-T_F)\bmod (F+1)) & H>T_F .
\end{cases}
$$

The expression is the familiar [Jenkyns–Mayberry formula](https://math.colgate.edu/~integers/xg7/xg7.pdf#page=4), equations (1) and (2) in Boros, Gurvich, Kitrossky and Makino. Here the inputs are the hidden, free and total card counts. We prove its validity for these positions directly. The formula gives the maximum $N$ exactly on the first branch. The second branch is always strictly below $H$.

**A useful turn.** For $0\le d\le H$, look at the first $d$ erasures on paper. Each witness card named only letters among these $d$ before starting the calculation. Together they name the entire set. Take every non-free card naming only these letters. You can reveal exactly $d$ bonuses this way and leave no new free card among the old labeled cards. You can simultaneously choose how many old free cards to keep. Thus any new free count $j$ from $d$ to $d+F$ is possible, except doing nothing when $d=0$ and $j=F$. The core stays empty after **every** turn, since any protected subset of the remaining letters would have been protected before. See [Peel](lean/Peel.lean) and [Arrange](lean/Arrange.lean).

**Why the proposed value cannot repeat on a turn.** From the first branch the bound on remaining cards decreases. From the second, revealing $d$ leaves at least $d$ free and $H-d$ hidden. A first-branch child has at least $H$ total cards. A second-branch child of equal value must have exactly $F$ free cards, since the intervals $[T_j,T_{j+1})$ are disjoint. Hence $0\le d\le F$ and equality of the two residues requires $d$ divisible by $F+1$. This forces $d=0$, which lowers the free count.

**Reaching a smaller target $k<H$.** Choose $j$ with $T_j\le k<T_{j+1}$. In either branch $j\le F$. Set

$$d=(H-1-k)\bmod(j+1).$$

Then $d\le j$ and $H-d>k$. Use the useful turn to leave $j$ free. If $d=0$ and $j=F$, the target would equal the current second-branch value, excluded by hypothesis. The child is on the second branch and the remainder gives $k$.

**Reaching a smaller target $k\ge H$.** We must be on the first branch. Take $N-k$ visible cards, preferring non-free cards. Either the free count cannot decrease, or all the non-free cards have been taken and no hidden cards remain. The first branch persists with exactly $k$ cards. This proves the formula by the first-missing-number rule. See [Triangle](lean/Triangle.lean) and [Value](lean/Value.lean).

## Equal groups of bonuses

Keep the copy condition and suppose all bonuses erase by steps of size $r$. Put $h=H/r$, $f=\lfloor F/r\rfloor$ and $b=F\bmod r$. Then

$$
g =
\begin{cases}
N & h\le T_f,\\
r\big[T_f+((h-1-T_f)\bmod(f+1))\big]+b & h>T_f .
\end{cases}
$$

Each hidden class is erased as a whole, so every class has size exactly $r$. Every reveal size is a multiple of $r$. The previous useful turn with $d$ erasures can leave any free count from $rd$ to $rd+F$. If the value repeated on the second branch, quotient and remainder would force the same $f$ and $b$ at the child, and $d=0$ as before. To reach $k<H$, first target $\lfloor k/r\rfloor$ using the previous arithmetic and leave $rj+(k\bmod r)$ free. This fits when $j<f$ or $d>0$. If the target quotient is already the current second-branch quotient, just reduce the free remainder. The high-target argument is unchanged. See [Packets](lean/Packets.lean), [Scale](lean/Scale.lean) and [Uniform](lean/Uniform.lean).

## One extra blank

Take $T_{n+1}$ named bonuses and any $B$ nonempty labels including the singleton for every letter. The deck erases. With $n$ blanks its value is $T_{n+1}-1$. With $n+1$ blanks its value is $T_{n+1}+B+n+1$. The jump is $B+n+2$.

Ten letters have $2^{10}-1=1,023$ nonempty subsets. With all these labels the value jumps from 9 to 1,037 as the number of blanks goes from three to four. [Jump](lean/Jump.lean) proves this for **any** 1,023 nonempty labels containing every singleton, and proves the general jump. [EDITS.md](EDITS.md) handles the chain puzzle even when erasure gets stuck.
