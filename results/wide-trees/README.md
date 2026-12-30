# A million coins

[Play offline](play.html) · [Try the puzzle](puzzle.png) · [Answer](answer.png) · [Illustrated note](note.pdf) · [Full proof](PROOF.md) · [Post text](POST.md)

In [Oginuma and Shinoda's LinkStones](https://arxiv.org/pdf/2612.31793v1#page=12), how much is a blank tree worth if no dot has more than $d$ neighbors? We use a separate pile of coins to explain the Sprague–Grundy value. This degree question is our formulation of a direction suggested in Section 6. No publication priority is claimed.

* At every degree limit $d\ge3$, exactly the integers from 0 to $2^d$ occur. The least maximum degree to match a million coins is 20.
* A single tree can provide any finite list of designated opening scores below $2^d$, including repeats. At $d\ge4$ it can provide **exact** multiplicities in the top quarter. With 20 neighbors one tree gives 262,144 different piles their own unique winning starts.
* The [16-dot example](../thin-trees/lean/Maximum.lean) is from the earlier degree-three work. The result here concerns arbitrary degrees. These are existence constructions. They do not minimize the number of vertices.

## Reproduction

Run the commands from this directory with Python 3.10 or newer. Keep the adjacent [tree-values](../tree-values/) and [thin-trees](../thin-trees/) folders.

```text
python -B verify.py --full
python -B replay.py --recheck --negative
```

[verify.py](verify.py) reads explicit edge lists, checks each small tree literally, and runs the path and fork calculations on all 1,024 ordered acyclic option graphs on five states. It uses the first fork's proven law for the enlarged second fork. The default run uses four states. Finite tests supplement the proof.

[replay.py](replay.py) builds from source with Lean 4.33.1 and Std. It accepts a toolchain bin folder with `--bin`. The [audit](lean/Audit.lean) checks theorem names and axiom reports. The negative test interchanges two fork choices and requires Lean to reject the proof.

Open [play.html](play.html) locally to try the puzzle against a perfect opponent. Run `node check-play.cjs` to test the replies at every one of 4,841 nonterminal positions with zero through eight coins, plus simulated interactions with the controls.

## Formal scope

* [Wood](lean/Wood.lean) and [Regroup](lean/Regroup.lean) define the forest moves, zero test and regrouping. [Stem](lean/Stem.lean) proves pairing with arbitrary continuations.
* [Forks](lean/Forks.lean) verifies every entry of the two-fork calculation. [Cut](lean/Cut.lean) and [Gates](lean/Gates.lean) prove agreement below the cutoff under arbitrary changes past the gates.
* [Ports](lean/Ports.lean) and [Sites](lean/Sites.lean) prove the local degree bound and existence of a protected opening for any prescribed score. [Backward](lean/Backward.lean) proves the extra gate openings miss the selected interval, with the enlarged reverse budget.

The [written argument](PROOF.md) identifies forests with the components left after marking a tree, assembles the pieces on a common path, classifies the possible starts and concludes the blank-value and multiplicity theorems. These graph assembly steps are outside the Lean formalization. The [general upper bound](../thin-trees/lean/Degree.lean) and [small cases](../thin-trees/lean/Spectrum.lean) have their own earlier graph proofs.
