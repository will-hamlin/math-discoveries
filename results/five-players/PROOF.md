# When three players can beat any pair

## Statement and game rules

Play the [uniform game](../winner-thresholds/PROOF.md) with $c=1$. We index boxes from zero. Box 0 holds ones. For the first $k+1$ boxes the weights are $1,2,4,\ldots,2^k$. Each later weight is the sum of the preceding $k+1$ weights. Write $a_i$ for the number of counters in box $i$.

* A split at $i$ trades two counters there for one in box $i+1$. If $i\ge k$, it also puts one in box $\max(0,i-k-1)$. In particular the first move trades two ones for a two.
* A combine at $i\ge1$ takes one counter from each box from $\max(0,i-k)$ through $i$, and one more from box 0 if $i<k$. It creates one in box $i+1$.

These are the [published rules](https://www.fq.math.ca/Papers1/60-5/miller1.pdf) with the duplicated first move listed only once. They conserve weight and terminate, as in the [shared proof](../zeckendorf/lean/Termination.lean). There is no pass. Each of the two teams knows the full play and may coordinate its choices.

**Theorem.** For $k=1,2,3$ respectively, the least $N$ for which every seating gives the team of three a forced win for every $n\ge N$ is $11,28,62$. For $n=N-1$, the pair in seats 3 and 4 can force the last move. For $k=1$, the pair in seats 3 and 5 loses for all $n\ge2$.

## Equal boards at different turns

Number turns from zero. Seat 1 moves on the first turn. Write $W(a,t)$ when the pair can force the last move from board $a$ after $t$ moves. At a terminal board use the actual owner of turn $t-1$. Let $P$ be the two residues of its turns modulo five.

Suppose $(P+d)\cap P$ is empty. Then $W(a,t)$ and $W(a,t+d)$ are incompatible. Otherwise we could maintain two identical boards, taking the pair’s prescribed move whenever it controls one game and copying that move in both games. It never controls both. When it controls neither, copy any legal move. Termination gives two last movers whose turns differ by $d$. Both would have to be in $P$, a contradiction. This also handles two equal terminal boards. See [the shared coupling lemma](../team-repair/lean/Apart.lean).

## Why seats 3 and 5 cannot force a win

Consider the Fibonacci case and seats 3 and 5. A shift of one turn is incompatible. We write only non-unit counters below. The missing ones are determined by the total $n$.

For $n=2$, player 1 ends the game. For $n=3,4$, the first two players make a two and then a three, ending the game. For $n=5,6$, after the same opening player 3 can only make a two. Player 4 combines it with the three to make a five and wins.

Now take $n\ge7$. Assume the pair has a winning strategy. Players 1 and 2 make a two and then a three. Player 3 must make a two. After three moves the board has a two, a three and $n-5$ ones. Player 4 can choose either row.

| Player 4 plays | Board after four moves | Player 5 can play |
| --- | --- | --- |
| $2+3\to5$ | $X=\{5\}$ | Only $1+1\to2$, reaching $Z=\{2,5\}$ |
| $1+2\to3$ | $Y=\{3,3\}$ | $3+3\to1+5$, or $1+1\to2$ if $n\ge8$ |

The pair must be able to win on **both** rows, since the choice belongs to its opponents. On the second row, splitting the threes reaches $X$ after five turns. The first row already forces $W(X,4)$, so $W(X,5)$ is impossible. This settles $n=7$.

The only remaining reply on the second row makes a two. Player 1 can now split the threes into a one and a five, reaching $Z$ after six moves. But the first row forces $W(Z,5)$. Again the two turns differ by one, which is impossible.

## From a finite set of boards to every larger start

Fix the game and the two seats. The [certificate](certificates.json) for that case has a starting value $B$ and rows $[t,a_0,a_1,\ldots]$, with trailing zeros omitted. Count rows from one. For any fixed integer $z\ge0$, add $z$ ones to **every** listed board. Interpret variable $i$ as $W$ for the resulting board and the listed time at row $i$. The same $z$ is used throughout.

The following clauses must hold if the pair can win from $B+z$ ones.

1. **Start.** Row 1 represents turn zero on $B$ ones. Its variable is true.
2. **Disjoint turns.** For identical listed boards at incompatible times, include $\neg i\lor\neg j$.
3. **Opponent’s turn.** A listed legal move from row $i$ to $j$ one move later gives $\neg i\lor j$. The pair must survive that reply. Adding $z$ ones preserves the move and the resulting board.
4. **Pair’s turn.** Use only rows with at least two ones and a listed child for **every** legal move. Add $\neg i\lor j_1\lor\cdots\lor j_r$. There is at least one child because two ones can be combined. No move ever consumes more than two ones. Consequently the extra ones cannot enable another move here.

Rows without sufficient information impose fewer constraints. No unlisted child is presumed to lose. A contradiction from this subset of necessary clauses suffices. Rows having the same board and the same turn modulo five can be kept separate.

The signed integers in `lemmas` are literals. To check a new clause, assume the opposite of each literal, then force every sole remaining literal of an unsatisfied clause. Reaching a clause with all literals false proves the new clause. Append it and continue. The last clause is empty, so the initial constraints are inconsistent. The [first checker](verify.py) reconstructs the initial constraints from the boards. The [second](independent.py) ignores the learned clauses, merges equal board and phase pairs, then branches on a positive clause whenever forced assignments run out. The all-false assignment satisfies every remaining clause containing a negative literal. Thus the branching rule is exhaustive.

The 30 certificates contain 1,584 rows in total. The largest $B$ for each game is 14, 30 or 69 respectively. The impossibility of a forced win for the pair implies a forced win for the other team by backward induction in a finite two-team game.

## Closing the finite intervals and proving sharpness

On a terminal board the team containing the preceding mover wins. At an internal board a team wins if at least one child wins on its own turn, or if every child wins on an opposing turn. This determines the [complete table](WINS.md) by recursion.

There is also a shorter certificate of the **cutoffs alone**. Wherever $B$ exceeds the desired cutoff, [the generator](emit.py) constructs a winning strategy for the larger team at each missing start. It keeps one legal move on its own turns and every legal move on opposing turns. The three lower-bound witnesses use the same recursion with seats 3 and 4 as the winning team. The seats 3 and 5 result includes the starts from two through seven. In all, 42 finite upper-bound strategies and three lower-bound strategies supplement the 30 unbounded arguments.

[Bridge.lean](lean/Bridge.lean) proves the validity of the four clause types against the original, infinite-index board representation. A listed board has entries only at indices 0 through 6. The transition test checks box 7 as well, so a carry beyond that representation cannot disappear. Higher inputs are impossible because every move needs a counter at its own index. [Finite.lean](lean/Finite.lean) checks terminal outcomes, legal moves and completeness of opponent replies. [Final.lean](lean/Final.lean) combines all ten unordered pairs for each game. The formal seat indices are one less than the labels in this note.

The declaration `Five.sharp` states both directions for any proposed cutoff. `Five.never35` is the Fibonacci impossibility. The full list of individual small starts is checked separately in Python. No external solver or computational axiom is used in these Lean proofs.
