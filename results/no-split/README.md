# Either player can prevent all splits

[Bołdyriew et al., Conjecture 6.7](https://par.nsf.gov/servlets/purl/10318394#page=19) · [Preprint Conjecture 7.7](https://arxiv.org/pdf/2009.12475#page=18) · [Proof](PROOF.md) · [Sources](STATUS.md) · [Lean](lean/Force.lean)

Start with $a_r$ unit coins, where $a_1=1,\ a_2=2$ and $a_{i+1}=i a_i+a_{i-1}$. The first values are $1,2,5,17,73,382,2365,\ldots$.

**The proposed strategy works for either seat.** On your turns take the first available combine in the order

$$ C_3,\ C_2,\ C_4,\ C_5,\ C_6,\ \ldots,\ C_1\text{ last}. $$

Here $C_1$ joins two units. For $i\ge2$, $C_i$ joins $i$ coins of value $a_i$ and one of value $a_{i-1}$. A split is allowed when some box $i\ge2$ holds at least $i+1$ coins. Under the strategy the opponent never gets such an opportunity.

## Who wins?

The last move wins. When $r$ modulo 8 is **2, 3, 4 or 7**, Player 1 wins by the strategy above. For the other residues Player 2 wins by using it. This classifies starts at sequence terms. For example, $a_6=382$ lets Player 2 force exactly 252 moves against any replies.

The key is to bound the number of coins **below** every available combination. A separate arithmetic argument rules out getting stuck with three 2s and no units. The start matters. On six units a player can leave three 2s after just three moves.

## Check

Run in this directory with Python 3 and Lean 4.33.1, Std only.

~~~sh
python -B verify.py
python -B replay.py --recheck --negative
~~~

The independent program exhausts both seats' response trees up to $a_9=137861$, visiting 257,869 states across the runs. It also checks the ordinary adversarial game with all splits by minimax through $a_6$ and the parity formula through $a_{160}$. At the repository root, use `python -B verify.py --no-split`.

[Board.lean](lean/Board.lean) proves the arithmetic obstruction. [Caps.lean](lean/Caps.lean) proves the turn invariant. [Force.lean](lean/Force.lean) constructs finite strategy trees for both seats. [ExactLength.lean](lean/ExactLength.lean) proves the forced length and its period-eight parity. [Audit.lean](lean/Audit.lean) lists the checked statements. The negative control changes 252 to 253.
