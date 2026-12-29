# Why the circular solver works

A player facing a full board loses. In any other position after the
opening, the player to move loses precisely when **none** of the
available moves leaves a losing position. We give a finite certificate
that [table.txt](table.txt) obeys this recursion for every width.
The certificate can be checked without knowing how the table was found.

## 1. Where to start reading

Encode a column by the subset of its three occupied rows, with weights
1, 2 and 4. Rotate the word to put a nonempty column first. The suffix
before the cut is now at the end. [Rotation.lean](lean/Rotation.lean)
proves that cyclic shifts carry moves in both directions and preserve
the outcome. The empty board is handled separately by testing the
single-square openings.

Call the old columns immediately before, at and after a site $p,x,z$.
Let $V(x)$ be $x$ with its vertical neighbors included. A turn replaces
each $x$ by a superset $y$ of $x$ satisfying

$$
D(p,x,y)=y\setminus(p\cup V(x))\subseteq z.
$$

At least one inclusion $x\subseteq y$ must be strict. These conditions
use **old** columns on both sides, including at the join. Width one
simply uses the same old column three times. [Board.lean](lean/Board.lean)
proves the equivalence to the neighbor rule using the mask lemmas in
[Game.lean](../columns/lean/Game.lean).

## 2. A restriction that survives a turn

A **break** occurs when $x$ is nonempty and shares no row with the
preceding column $p$. Count these around the whole cycle, including
the last-to-first transition. A single starting stone has at most one
break. A suitable domain for the proof is all words with a nonempty
first column and at most one break. This includes positions outside
ordinary play. We only need closure under moves.

Write $B(p,x)$ for the zero-or-one break indicator. Let $q$ replace
$p$ and $y$ replace $x$. Set $C(p,q,x)=1$ when $p$ was empty and
$q$ meets $x$, and zero otherwise. Then

$$
B(q,y)+C(p,q,x)\le B(p,x)+C(x,y,z).
$$

If $x$ was occupied, an old overlap survives. Also, when $C(p,q,x)=1$,
the old break disappears. If $x$ was empty, a new break requires a
nonempty $y$ disjoint from $q$. Its stones cannot have come from $p$,
so they need $z$ and $C(x,y,z)=1$. This proves the inequality. Summing
around the cycle cancels all the $C$ terms. No turn increases the break
count. The first column stays nonempty.

Now induct on the number of empty squares. Any marking on this domain
that satisfies

> A board is marked if and only if no strict legal turn reaches a marked board.

must coincide with the losing positions. [Separation.lean](lean/Separation.lean)
proves both closure and the induction, independently of the table.

## 3. A finite check of every possible turn

Each row of the table gives eight destination states, in column order
0 through 7, then a bit saying whether to mark a word ending here. Start
in state 0. State 1 is an unmarked sink. The proposed table has 3,237
rows. It suffices to check the quoted statement at every possible end
of a word. We do this in two ways.

### Guess the join, then check it

Fix the first old column $f$. The only extra information needed from the
old last column $p_{\rm last}$ at the first step is
$w=p_{\rm last}\setminus V(f)$. Read $f$ as if its predecessor were $w$.
If $f$ is the top square alone, $w$ can be empty or the bottom square.
Reflect this for the bottom square. Otherwise $w$ is empty. This gives
nine cases. Reject an end of word if the guess disagrees with the actual
last column.

After a nonempty prefix, remember the last old column $p$, the state
$i$ of the original word, the number of internal breaks, and a set of
pairs $(q,b)$. A pair records a possible **strict** change to the prefix.
The changed prefix reaches state $q$ and still needs all rows of $b$
in the next old column. Pairs with $q=1$ can be dropped forever. To read
old column $x$ do both of the following.

1. Start a new change here for each $y\supsetneq x$. Insert
   $(\delta(i,y),D(p,x,y))$.
2. For each old pair $(q,b)$ with $b\subseteq x$, and every
   $y\supseteq x$, insert $(\delta(q,y),D(p,x,y))$.

Here $\delta$ is the table transition. Update $i$ with the original
$x$. At the first letter use $p=w$, $i=0$, no pairs and no internal
break. Skip extensions with two internal breaks. By induction these
pairs account for every relevant alternative. Its first changed
column uses rule 1, and every later column uses rule 2.

At the end, check the last-to-first break and the guess $w$. A strict
move reaches a marked word exactly when some pair has $b\subseteq f$
and a marked state $q$. Check that this is the opposite of the marking
of $i$. This is the entire test.

| First mask | Guess | States |
| ---: | ---: | ---: |
| 1 | 0 | 17,616 |
| 1 | 4 | 17,702 |
| 2 | 0 | 5,489 |
| 3 | 0 | 7,032 |
| 4 | 0 | 17,616 |
| 4 | 1 | 17,702 |
| 5 | 0 | 1,855 |
| 6 | 0 | 7,032 |
| 7 | 0 | 1,875 |

[Check](lean/Check.lean) defines the local test. [Tickets](lean/Tickets.lean)
and [Accept](lean/Accept.lean) prove its meaning. [Classify](lean/Classify.lean)
covers all nine joins. [Replay](lean/Replay.lean) computes a list of
states for each case and proposes proofs. Each entry includes the
end-of-word test and destinations for **all** admissible next letters.
The kernel checks the equalities by reduction. A separate proof
includes the initial state. Induction on the number of letters now
covers every finite width, even if a state occurs many times. Neither
the proposed state enumeration nor a claim that a lookup has no
collisions is an assumption in the theorem.

### Remember both ends

The independent [Python check](verify.py) avoids guessing $w$. It starts
a changed first column using no predecessor, stores its unmet rows, and
on reading the second old column removes any rows that column supplies.
The remainder must be present at the end. Thus pairs become triples
$(q,a,b)$, with $a$ owed by the last column and $b$ by the next old
column. For a single column the unmet rows are tested against that same
old column. At a valid end require $a\subseteq p_{\rm last}$ and
$b\subseteq f$ for success. This traversal visits **60,091 states and
245,023 transitions**. The two counts of states differ because the
stored information differs.

## 4. From the table to the short rules

For an opening, read the selected square followed by blanks. For a
reply at width $n\ge3$, rotate to put the opening first. The word after
the reply has the form

$$a,\ b,\ \underbrace{0,\ldots,0}_{n-3},\ c.$$

Here $a$ is the opening plus any vertical additions, and $b,c$ are
the two possible horizontal additions. At least one addition is needed.
The pair $a,b$ has only 64 possibilities even without these restrictions.
After any such pair the state following 25 blanks equals the one
following 28 blanks. From identical states, reading any further suffix
gives identical answers. This propagates all three residue classes
from widths 28, 29 and 30 forever. Direct calculation gives the
remaining small widths. The proof for starts also checks the
one-column prefix directly.

[Openings](lean/Openings.lean) gives every winning square. From width
20, exactly the multiples of three favor the second player. A period
must preserve those multiples. Any proposed onset at or before 19
fails there, since 19 favors the second player but 19 plus any positive
multiple of three favors the first. The same reasoning gives the exact
onset for the winning row sets. [Second](lean/Second.lean) and
[Replies](lean/Replies.lean) prove the response table from 25.
[Puzzle](lean/Puzzle.lean) shows that the rule still fails at 24, where
two neighbors are required, and gives the unique reply at 27.
[Audit](lean/Audit.lean) assembles the unconditional theorems.

## 5. Finding the table and using it

[discover.cpp](discover.cpp) solves bounded words through length 62.
It stores sets of suffixes as shared decision trees and takes their
unions to represent alternatives. At each node it processes masks in
descending order. A strict superset is numerically larger, so the
corresponding suffix set is available when needed. To propose an
infinite machine, identify prefixes behaving alike on suffixes through
length 32 and keep one representative per class. This last step is a
guess. Section 3 tests the result independently of both cutoffs.

[cylinder.py](cylinder.py) first tests connectivity of the occupied
squares. This is necessary because each new square touches an old one.
It is sufficient because a spanning tree lets us add the squares one at
a time. To count all winning turns from an unmarked position, enumerate
the choices in each column against the original board. Merge paths
arriving at the same table state, adding their counts and retaining a
path of least cost. The available choices in later columns are identical
for all such paths. The unchanged word cannot be marked here. From a
marked position the count is zero by the theorem. For fixed table size,
reading a position and finding a winning turn take a linear number of
column steps. Exact counts can require integers that grow with the width.
