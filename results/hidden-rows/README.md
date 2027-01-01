# Can you pick the winning row before you see the bar?

Play three-row Chomp. The top row has nine squares. The other two have between seven and nine each. You must choose the row for your first bite now. Then you learn just the middle length and must choose the square. The whole board is revealed after that bite.

**Can you guarantee a win?**

[Puzzle image](puzzle.png) · [Solution image](answer.png) · [Four-page explanation](note.pdf) · [Post](POST.md)

<details>
<summary>See the solution for width nine</summary>

Choose the bottom row. Count squares from the left.

| Middle length | Bite square | Leave the opponent |
| ---: | ---: | :--- |
| 7 | 3 | $(9,7,2)$ |
| 8 | 1 | $(9,8,0)$ |
| 9 | 7 | $(9,9,6)$ |

Each result is losing for the next player. All three bites are legal even if the hidden row has only seven squares. The three rows are left aligned. You remove the chosen square and everything to its right and make the same cut in the rows below. The first square at upper left is poison.

</details>

## The general result

Write the lengths as $p\ge q\ge r\ge0$, with $p>0$. Keep the top row full. Either shorter row can have up to $g$ squares missing at the right. At **every width**, the player can choose a winning row using $p$ alone and then choose a winning square using only $p,q$ whenever

$$
1663g < p+1579.
$$

For example, at width one million the guarantee allows 602 missing squares on each shorter row. The constants are conservative. The nine-square puzzle uses the exact threshold below.

**The exact rule.** Look at the unique winning opening of the full rectangle and call the bottom length it leaves $z$. For the promise $p\ge q\ge r\ge a$, the plan works exactly when $a>z$. Choose the same row as the full rectangle. For a middle-row win the same square works. For a bottom-row win every admissible middle length needs a different square in that row. The opening theorem and propagation behind this rule are due to [Erez Sheiner](https://arxiv.org/abs/2605.23837v2). The uniform guarantee uses the following two bounds.

## Two bounds on all losing boards

Every losing board, including those with an empty last row, satisfies

$$
p+1579\le1663(p-r),\qquad
832p+r\le832(q+r)+874.
$$

* **Almost full.** Fix any gap $g$. All losing boards with $p-r\le g$ have $p\le1663g-1579$. This gives a finite search for each fixed gap, even with the middle length unrestricted between the other two.
* **Shorter rows on a budget.** Fix any $h\ge0$. If $q+r\le p+h$, a losing board must have $r\le832h+874$. Thus even at unbounded width only finitely many bottom lengths need be considered for each budget. For $h=9$, [a dedicated argument](../eleven/) gives the much sharper exact list from width 64 on.

## Why this matters for the 2005 growth problem

Let $D(n)$ be the unique top length making $(D(n),n,n)$ lose. Let $A(n)$ count the widths from 1 through $n$ whose winning opening on the full bar is in the bottom row. At each $n\ge0$,

$$
\frac{2495n+1621}{1663}\le D(n)\le\frac{1663n+874}{832},
\qquad
\frac{832n-874}{2495}\le A(n)\le\frac{831n+42}{1663}.
$$

The diagonal is separated from **both** slopes $3/2$ and $2$ by fixed positive amounts, up to additive constants. The same holds for the opening count and slopes $1/3$ and $1/2$. This works without a convergence hypothesis. The exact limits suggested in [2005](https://research.tue.nl/files/1993931/624288.pdf#page=9) remain open here.

[Proof](PROOF.md) · [Formal statements](lean/Audit.lean) · [Earlier work and scope](STATUS.md) · [Complementary frequency bounds](../chomp-growth/)

## Verification

Use Python 3.10 or later. For the Lean replay, run `lake exe cache get` in [formal](../../formal/) for its pinned Lean and mathlib 4.33.1 environment. Then from the root run

```sh
python -B results/hidden-rows/verify.py
python -B results/hidden-rows/replay.py --recheck --negative
```

The finite check uses the two game engines from [the earlier growth project](../chomp-growth/verify.py). It compares every board through width 64, enumerates every winning first bite in the promised ranges, checks 501,501 table entries and recomputes the two counts in 2,011 windows. The formal proof is independent of these experiments. It rebuilds 22 modules, including nine [shared modules starting with the game rules](../chomp-growth/lean/Game.lean), checks the named statements for unexpected axioms and replays the declarations with leanchecker. The negative test asks the proof to establish a bound false at $n=0$. The verifier rejects that change.
