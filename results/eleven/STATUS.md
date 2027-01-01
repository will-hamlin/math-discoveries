# Credit and scope

Checked 31 December 2026 in Denver, 1 January 2027 UTC.

## What was known

* [Doron Zeilberger, *Three-Rowed CHOMP* (2001)](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/chomp.pdf) and its [symbolic table](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oChomp115) give formulas for fixed small bottom rows. The individual infinite families on our list have precedents. [Brouwer, Horváth, Molnár-Sáska and Szabó (2005), §§8.1–8.9](https://research.tue.nl/files/1993931/624288.pdf#page=6) describe the recurrence, the diagonal and the one-parameter families recorded in OEIS A029903 through A029905.
* [Erez Sheiner (2026)](https://arxiv.org/abs/2605.23837v2) proves uniqueness of the winning opening for the three-row rectangle. The [foundation audit](https://github.com/erezsheiner/three-row-chomp/blob/dff3660d25714241db79a414d5a4149c09fbf695/audit/full/CANONICAL-FOUNDATIONS.md#L45) in his research library **already states** the target $D(q)+10\le2q$ for $q\ge37$ and flags its proof as outstanding in that audit. The [Lean mapping](https://github.com/erezsheiner/three-row-chomp/blob/dff3660d25714241db79a414d5a4149c09fbf695/audit/full/lean/MAIN-CLAIM-MAPPING.md#L83) explains why an earlier estimate there does not establish it.
* [Gaoqiang Liu, *Near-rectangular P-positions in three-row Chomp with deficit at most six*](https://zenodo.org/records/24143191), §4, proves $f(q,r)\le q+r-5$ for $q\ge r\ge20$ by propagating bounds from Zeilberger's low rows. This is a direct precursor of the induction used here. His classification asks about $[n,n,n-g]$ with $1\le g\le6$. Our classification asks about $q+r-p\le9$ with no restriction on $p-q$. His [single-step paper](https://zenodo.org/records/24143194) studies $D(q)-D(q+1)$.

## What is proved here

The [proof](PROOF.md) supplies a finite certificate for the previously stated diagonal inequality, a stronger estimate over the triangle and the exact list of eleven eligible shapes at every width from 64 on. Completeness requires excluding all larger bottom lengths. No bound on the width is used in that exclusion. The examples at widths 63 and 64 locate the threshold. The replay starts from the game's legal moves, without importing external tables as axioms.

I checked the works above, Sheiner's proof index and searches for three-row Chomp, the diagonal inequality, narrow losing families, near-rectangular positions and the relevant integer sequences. I found no prior proof of the full classification in this range in those sources. Public searches can miss other proofs. The formal verification addresses correctness only.
