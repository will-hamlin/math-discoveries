# What earlier results imply for Problem 58

[Our one-move proof](PROOF.md) · [Priority review](../../docs/counter-games-priority.md#46-parallel-lines)

[Larsson, Saha and Yokoo, v4](https://arxiv.org/html/2307.12458v4) already give the outcome of **every one-move game** in Lemma 18. For the move $(1,2)$ their losing regions say precisely that $\min(x,\lfloor y/2\rfloor)$ is even. The step in our example is to follow that known pattern on parallel lines and find the earliest possible start for **any** period. This answers their Problem 58 with the uniform quantifiers in Definition 56.

There is a second route to a negative answer using an earlier three-move theorem. We explain the implication here because a theorem about the start of **one prescribed period of the full values** need not by itself rule out an earlier period of the winners.

## Two translations from November 2026

Take the moves $(2,5),(5,2),(7,7)$. Let $G$ be the Sprague–Grundy value. Zero means a loss. [Shubham Hemant Chakrawar, 27 November 2026](https://hexagonmath.org/2611.01142v1) gives the following identities for this game. See [theorem `threeQ_2_5`](https://github.com/ChakrawarShubham/leaper-subtraction-games-lean/blob/8288c79f97f5d23dcd1bed6519f38bd6ecc74734/lean/src/ThreeQInst_2_5.lean#L22) and the [move and value definitions](https://github.com/ChakrawarShubham/leaper-subtraction-games-lean/blob/8288c79f97f5d23dcd1bed6519f38bd6ecc74734/lean/src/ThreeDefs.lean#L26).

* $G(x+22,y+34)=G(x,y)$ if $y-x\ge2$.
* $G(x+56,y+56)=G(x,y)$ if $x\ge22$ and $0\le y-x\le13$.

[Nikita Miropolskiy, 28 December 2026](https://hexagonmath.org/2612.10173v1) proves a family of such results. Putting $m=1$ in [`periodicity_nat`](https://github.com/nikat/ai-math-results/blob/eea776dff007a28483fd26908f7313b64b4907a3/results/vector-subtraction/GrundyPeriodicity.lean) gives the same two identities. We found no explicit statement about Problem 58 in either source. The deduction below concerns the winner.

## Why every rational line settles

By symmetry, after discarding a finite beginning and exchanging the piles if necessary, we may work above the diagonal. Write a lattice point as $(x,x+d)$. Along the line, $x$ and $d$ are affine integer functions of the step number, with $x$ increasing and $d$ nondecreasing. If $d$ stays at 0 or 1, the second identity suffices.

Otherwise, once $d\ge2$, undo the first translation

$$j=\min\big(\lfloor x/22\rfloor,\lfloor(d-2)/12\rfloor\big)$$

times. Each inverse step lands at gap at least two. This preserves the value and leaves a first coordinate $x'=x-22j$ and gap $d'=d-12j$.

Split the step numbers into residue classes modulo $132$, a multiple of both 22 and 12. Within each class the two floors are affine, so eventually the same one attains the minimum. The reduced coordinates are then affine and nonnegative.

* If the first floor wins, $x'<22$ is constant. Either $d'$ is constant or it tends to infinity. In the latter case the second pile eventually never restricts play. Each move takes at least two from the first pile and at most seven from the second.
* If the second floor wins, $2\le d'\le13$ is constant. Either $x'$ is constant or it grows and the second identity gives eventual periodicity, with 56 steps within this class sufficient.

The finitely many classes therefore give eventual periodicity on the line.

## Why the starts cannot be bounded

The terminal board $(0,5)$ loses, but $(56,61)$ wins. The [independent check](verify.py) computes the two outcomes directly by the move recurrence. For each $j\ge0$, translating both points $j$ times by $(22,34)$ gives opposite outcomes 56 steps apart on the diagonal

$$y=x+5+12j,\qquad x=22j\ \text{and}\ 22j+56.$$

Far enough along that same diagonal, 56 is a period by the two identities. If **any** positive period began by $x=22j$, we could use it to move the two different outcomes together arbitrarily far into the 56-periodic tail. There they must agree, a contradiction. Thus even the earliest possible starting point tends to infinity.

We inspected the pinned statements and definitions without rebuilding the external Lean projects. The repository's [Lean verification](lean/Audit.lean) covers its own elementary family. The separate three-move comparison above is a written deduction using the cited results.
