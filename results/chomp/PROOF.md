# More than half of all Chomp prefixes fail

[Puzzle](README.md) · [Four-page note](note.pdf) · [Lean audit](lean/Audit.lean) · [Source and scope](STATUS.md)

Write a position as $(a,b,c,d)$ with $a\ge b\ge c\ge d\ge0$ and $a>0$. Row one contains the poison at its left end. A safe bite shortens one row and caps every later row at that new length, leaving the poison. Thus a player with no safe bite loses. A losing position, also called a P-position, has no safe move to another losing position. From a winning position at least one such move exists.

Call a prefix $(a,b,c)$ **extendible** if some $0\le d\le c$ makes $(a,b,c,d)$ losing. This includes $d=0$, as in [Garg, §3 and §8 question 1](https://arxiv.org/pdf/2604.25952v2#page=9).

## The counterexample

For any $n\ge1$ and $1\le c\le n$, the prefix $(n+1,n,c)$ has no losing completion. Shorten row three to zero. Every choice of $d$ leaves the same two rows $(n+1,n)$.

These rows lose for the player to move. A safe cut of the first row to $t$ leaves $(t,t)$, so the reply is $(t,t-1)$. A cut of the second row to $t<n$ allows the reply $(t+1,t)$. This restores the difference of one with a smaller bar. The terminal case $(1,0)$ contains only the poison.

In particular, $(n+3,n+2,n+1)$ fails for every $n\ge0$. All three input lengths grow, and choosing a positive, strictly shorter last row still cannot help. The same bite works for any number of additional rows. The underlying two-row strategy is classical.

## The majority theorem

Let $E(a)$ count extendible prefixes with fixed $a$, and $E_s(a)$ count those with $a>b>c>0$. Both counts allow the full range $0\le d\le c$. For every $a\ge3$,

$$
4E(a)\le a^2+8,\qquad
4E_s(a)\le(a-2)^2.
$$

The respective totals of candidate prefixes are $(a+1)(a+2)/2$ and $(a-1)(a-2)/2$. Both bounds are strictly below half the corresponding total after division by four. Width 2 is exceptional. Exactly three of its six prefixes work.

### Count choices in a fixed slice

Fix $a,c$. Two losing positions cannot agree on any three of their four coordinates. A bite in the differing row of the larger board would reach the smaller one. The unchanged later rows all fit under the new length. In particular each extendible $b$ uses a different $d$. This also proves uniqueness in the first coordinate, correcting the suggestion in Remark 1 of the source.

Two exclusions sharpen this count.

1. If $c>0$, then $b=a-1$ never works by the two-row argument above.
2. If $a\ge3$ and $c\ge2$, then $d=1$ never works. A first-row bite to length 2 leaves $(2,2,2,1)$. Reflecting across the main diagonal interchanges rows and columns and preserves the moves. The reflected board is $(4,3)$, a losing two-row shape.

For $c=1$ and $a\ge4$, exclude $d=0$ instead. If $b\ge2$, shorten the first row to 2 and get $(2,2,1,0)$. If $b=1$, shorten it to 3 and get $(3,1,1,0)$. Both targets lose. To check the first, the possible safe moves lead to $(1,1,1)$, $(2)$, $(2,1,1)$ or $(2,2)$. Each allows a cut to the lone poison or to $(2,1)$. For the second target, cutting the first row to 1 or 2 gives $(1,1,1)$ or $(2,1,1)$, and cutting a later row gives $(3)$ or $(3,1)$. These likewise allow a reply to the lone poison or $(2,1)$.

### Add the slices

For $a\ge4$ and $1\le c<a$, there are at most $a-c$ choices for $b$ after the first exclusion, and at most $c$ choices for $d$ after the second. The end slices $c=0$ and $c=a$ contribute at most one each, by the single choice of $d$ or $b$ respectively. Thus

$$
E(a)\le 2+\sum_{c=1}^{a-1}\min(c,a-c)
=2+\lfloor a^2/4\rfloor.
$$

The sum is $m^2$ for $a=2m$ and $m(m+1)$ for $a=2m+1$, by adding the two arithmetic progressions. At $a=3$ the three losing boards are $(3,1,1,0)$, $(3,2,0,0)$ and $(3,3,1,1)$. The Lean bound needs only that $(3,3,3)$ cannot extend. For $d=0$ cut row two to 1, and for $d>0$ cut row three to 1. The targets are the first and third listed boards.

With $a>b>c>0$, the choices for $b$ run from $c+1$ to $a-2$. This gives

$$
E_s(a)\le\sum_{c=1}^{a-2}\min(c,a-2-c)
=\lfloor(a-2)^2/4\rfloor.
$$

For $a=3$, the only strict prefix is already ruled out by the staircase. These arguments prove both bounds, including the finite endpoints.

## A separate obstruction for wide gaps

Every losing board satisfies

$$
a\le b+c+d+1.
$$

Take each safe first-row cut to a length $t$ from 1 through $a-1$. The child must admit a reply to a losing position. That reply cannot be a first-row cut, since the original board could have made it directly. Record the square of the reply in one of the three remaining rows of the original board.

No square can be recorded twice. If two cuts $t<u$ shared a reply square, the two losing targets would be related by the first-row cut from $u$ to $t$. Indeed the common reply and truncation to length $t$ commute by taking minima. This injects the $a-1$ cuts into $b+c+d$ squares.

It follows that $a>b+2c+1$ rules out every completion. This covers the interpretation with $b,c$ fixed as $a$ grows. It also supplies $(9n,4n,2n)$ for $n\ge2$, where the lengths **and** the differences between them can be arbitrarily large.

## What was formalized

[Four.lean](lean/Four.lean) defines losing positions by recursion over the number of squares. [Missing.lean](lean/Missing.lean) checks the staircase, the seven-square board, the small targets and the two counting arguments. [Majority.lean](lean/Majority.lean) sums the bounds over all slices and proves the majority for both choices of domain. [Reach.lean](lean/Reach.lean) checks the injection of replies. [Audit.lean](lean/Audit.lean) exposes the game-level statements and the axiom reports. The separate [fixed-tail analysis](PERIOD.md) is verified computationally.
