# Can we prescribe a balanced union of cliques in a regular graph?

[Proof](PROOF.md) · [Eight-page illustrated note](note.pdf) · [Lean theorem](../../formal/Zykov/Question.lean) · [Flow and rounding](FLOW.md) · [Dense case](DENSE.md) · [Generator](construct.py) · [Independent check](check.py) · [Sources](SOURCES.md)

**Yes.** For every feasible triple in [Galvin and Marmorino’s Question 6.3](https://arxiv.org/pdf/2410.19959v1#page=28), a graph with the prescribed induced subgraph exists. The [formal proof](../../formal/) covers all orders.

Suppose an $`n`$-vertex graph exists in which every vertex has $`d`$ neighbors and no more than $`a`$ vertices can be chosen pairwise nonadjacent. Can we choose such a graph so that a large induced subgraph consists of $`a`$ disjoint cliques, as equal in size as possible? The requested subgraph has

```math
s=\min(\lfloor n/2\rfloor,n-d)
```

vertices, with $`s=0`$ when $`n=0`$. All edges inside each clique must be present and **no edges may run between the selected cliques**. The question allows choosing a new realization of the same parameters.

## An example on 19 vertices

Take $`n=19,\ d=6,\ a=4`$. The construction reserves the first row below. Every column is a clique. The numbers are vertex labels.

| | Column 1 | Column 2 | Column 3 | Column 4 |
| :--- | :--- | :--- | :--- | :--- |
| Selected | **0, 1** | **2, 3** | **4, 5** | **6, 7, 8** |
| Remaining | 9, 10, 11 | 12, 13, 14 | 15, 16 | 17, 18 |

The selected vertices induce three isolated edges and a triangle. Any independent set uses at most one vertex per column, and selecting one per column in the first row gives four. [The complete edge list](examples/19-6-4.json) fills every degree to six without adding any edge between first-row cells.

## How the construction works

Most cases follow the same plan as the example. Partition the vertices into two rows and $`a`$ columns. Start with the column cliques. Add edges only across columns and never wholly in the first row.

1. At the low end of the degree range, check a weighted matching condition on the columns.
2. At the high end, pass to the complement and bound the capacity of every relevant cut.
3. Interpolate the fractional graphs. A flow produces half-integer edge counts. Euler circuits then make those counts integral while preserving the degrees.
4. Distribute the counts across actual vertices. Odd-order graphs with independence number two and one exceptional cycle family use separate constructions.

The [theorem](PROOF.md) also gives necessary and sufficient conditions for feasibility. Determining which graph maximizes the **number** of independent sets is a different problem.

## Try a triple

From this directory, with Python 3.10 or newer, run

```sh
python -B construct.py 19 6 4 | python -B check.py
python -B check.py examples/11-6-2.json
python -B verify.py
```

The arguments are order, degree and independence bound. Use $`1\le d<n`$ and $`1\le a\le s`$. The output lists every edge and the selected parts. It also gives a partition certifying the independence bound. [The checker](check.py) works without the generator or its flow algorithm.

**Verification status.** [Lean verifies the full statement](../../formal/Zykov/Question.lean) and the feasibility test. Python checks individual graphs independently of the formal proof. The [source notes](SOURCES.md) distinguish the argument from existing constructions and describe the larger reproducible checks. No external review or priority claim.

## Rebuild the illustrated note

From this directory, run `uv run paper/typeset.py`. The [build script](paper/typeset.py) checks the [19-vertex certificate](examples/19-6-4.json), draws both vector figures with ReportLab and compiles the [Typst source](paper/note.typ) to [the PDF](note.pdf). To keep the original, provide `--output copy.pdf`. The math checks above run independently of this optional typesetting step.

[Back to the catalogue](../../CONTENTS.md)
