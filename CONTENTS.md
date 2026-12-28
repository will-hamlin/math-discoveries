# Catalogue

[Home](README.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

## Graph theory

### 1. [The most reliable edge can leave a smaller vertex cut](results/vertex-reliability/)

[Proof](results/vertex-reliability/PROOF.md) · [Illustrated note](results/vertex-reliability/note.pdf) · [Lean](lean/Discoveries/Seven.lean) · [Python](results/vertex-reliability/verify.py) · [Source](results/vertex-reliability/SOURCES.md)

**Counterexample to a published implication.** Every vertex survives independently with probability ½. A single edge added to a connected graph with minimum degree two can attain maximum reliability among all graphs on seven vertices with eleven edges while another addition achieves higher vertex connectivity.

**✅ Lean verified.** `Seven.counterexample` proves this assertion, `Seven.only_connectivity_increase` checks uniqueness of the connectivity improvement, and `Seven.two_profiles` bounds every survivor count for every eligible graph by one of two explicit rows.

**Further results.** The written proofs establish [minimality](results/vertex-reliability/MINIMALITY.md), the [exact probability where the optimal design changes](results/vertex-reliability/PROOF.md#an-exact-switch), and [the choices of two spectral heuristics](results/vertex-reliability/SPECTRAL.md).

### 2. [Galvin and Marmorino’s induced-subgraph question](results/induced-zykov/)

[Proof](results/induced-zykov/PROOF.md) · [Flow lemma](results/induced-zykov/FLOW.md) · [Dense case](results/induced-zykov/DENSE.md) · [Generator](results/induced-zykov/construct.py) · [Source](results/induced-zykov/SOURCES.md)

**Proposed affirmative answer to Question 6.3.** If a $`d`$-regular graph on $`n`$ vertices with independence number at most $`a`$ exists, one can choose such a graph to contain an induced balanced union of $`a`$ cliques on $`\min(\lfloor n/2\rfloor,n-d)`$ vertices. The proof also characterizes feasible triples.

**Written proof and partial formal verification.** [Lean checks the main construction](formal/) for at least three parts, excluding the one-vertex-short case. An independent checker has validated 20,427 generated graphs through order 64. The finite tests alone would not settle the question.
