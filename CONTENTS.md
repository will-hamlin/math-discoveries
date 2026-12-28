# Catalogue

[Home](README.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

## Graph theory

### 1. [The most reliable edge can leave a smaller vertex cut](results/vertex-reliability/)

[Proof](results/vertex-reliability/PROOF.md) · [Illustrated note](results/vertex-reliability/note.pdf) · [Lean](lean/Discoveries/Seven.lean) · [Python](results/vertex-reliability/verify.py) · [Source](results/vertex-reliability/SOURCES.md)

**Counterexample to a published implication.** Every vertex survives independently with probability ½. A single edge added to a connected graph with minimum degree two can attain maximum reliability among all graphs on seven vertices with eleven edges while another addition achieves higher vertex connectivity.

**✅ Lean verified.** `Seven.counterexample` proves this assertion, `Seven.only_connectivity_increase` checks uniqueness of the connectivity improvement, and `Seven.two_profiles` bounds every survivor count for every eligible graph by one of two explicit rows.

**Further results.** The written proofs establish [minimality](results/vertex-reliability/MINIMALITY.md), the [exact probability where the optimal design changes](results/vertex-reliability/PROOF.md#an-exact-switch), and [the choices of two spectral heuristics](results/vertex-reliability/SPECTRAL.md).
