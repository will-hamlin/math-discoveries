# Verification map

All paths are relative to this result. The [replay script](replay.py) pins the source bytes after line-ending normalization and compiles in a fresh directory. Use Lean and mathlib 4.33.1. After `lake exe cache get` in [formal](../../formal/), run the following from the repository root.

```sh
python -B results/eight/verify.py
python -B results/eight/replay.py --recheck --negative
```

The Python check is independent. It plays the rule from an empty seed and from the one-term seed, tests all three schedules, enumerates the printed maximum, and constructs examples in both directions through total width 24. The Lean replay compiles 22 files including [Audit](lean/Audit.lean), replays them with `leanchecker` and checks the named axiom reports. The negative control attempts to use the proof of 60 at the printed multiplier 42.

| Claim | Lean source |
| --- | --- |
| Eight-phase exclusions, exact greedy rule at all indices, genuine least period of the offsets even on any tail, arithmetic of the two failures | [Eight](lean/Eight.lean) |
| The concrete rule has exact band, multiplier 60, and meets the universal definition | [Sixty](lean/Sixty.lean) |
| Moving-window stream, intersection gain and bounded test | [Queue](lean/Queue.lean), [Plateau](lean/Plateau.lean) |
| Slot permutation, two-coordinate return and propagation to the infinite tail | [Routing](lean/Routing.lean), [Pairs](lean/Pairs.lean), [Forever](lean/Forever.lean) |
| Permutation order estimate | [Orders](lean/Orders.lean) |
| Initial seed, greedy selection, conversion to the bounded rule and exact number of occupied slots | [Seed](lean/Seed.lean), [Window](lean/Window.lean) |
| Counting distinct least periods and recovering a spare slot | [Profiles](lean/Profiles.lean), [Packing](lean/Packing.lean), [Strict](lean/Strict.lean) |
| Corrected upper bound starting at a finite cutoff | [Upper](lean/Upper.lean) |
| Build any admissible collection of periods, recover each length from the outputs | [Tracks](lean/Tracks.lean), [Schedule](lean/Schedule.lean), [Rules](lean/Rules.lean), [Markers](lean/Markers.lean) |
| Reverse the parameters and handle a full rotation | [Transpose](lean/Transpose.lean), [Rotation](lean/Rotation.lean) |
| Maximum over all periods and seeds, least input and output periods, attainment at exact extrema | [Optimal](lean/Optimal.lean) |

The structure `Mex.Nim z w p L` permits arbitrary distinct seed entries. It encodes greedy play by injectivity, legality and exclusion of every smaller unused value. An exclusion predicate is finite in each phase by the stated integer bounds. The structure accepts any forcing period. The final attainment statement proves minimality. `Mex.Factor` includes the rotation and all lcms of finite sets satisfying the count and sum constraints. `Mex.chosen` and `Mex.max_factor` prove that `Mex.sharp` is the maximum. `Mex.Nim.upper` gives the bound. `Mex.optimal` constructs a witness, proves an additive period of the stated size and proves divisibility of every eventual period by it.

No numerical guess about the length of the transient is part of the proof. All finite certificates in [Eight](lean/Eight.lean) reduce in Lean's kernel. No external solver, trusted numerical oracle or native decision procedure is needed.
