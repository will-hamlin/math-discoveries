# The most reliable edge can leave a smaller vertex cut

[Written proof](PROOF.md) · [Four-page illustrated note](note.pdf) · [Lean proof](../../lean/Discoveries/Seven.lean) · [Python check](verify.py) · [Sources](SOURCES.md)

**The claim.** Start with a connected simple graph with no leaves. If adding one edge makes it as reliable as *any* graph with the same final numbers of vertices and edges at some survival probability, must that addition also maximize vertex connectivity among the available moves? [Oliveira, Pinheiro Junior and de Moura Brito, §3.1.1](https://doi.org/10.1007/s12597-026-01151-9) say yes.

**Counterexample.** Connect each of A, B, C to each of 1, 2, 3, 4 except A–1 and B–2. Flip an independent fair coin for each vertex. Keep the heads. The network succeeds when at least one vertex remains and all remaining vertices can reach each other.

![Adding A–1 reaches the global maximum of 101 connected outcomes out of 128, but removing A and C isolates 2. Adding 1–2 survives any two removals and scores 99.](diagram.png)

**Where the two extra successes come from.** Only 12 of the 128 coin-flip outcomes distinguish these moves. A–1 connects seven of those, while 1–2 connects five. A–1 gains three connected triples on balance and gives up one connected five-set. The other 116 outcomes agree.

The key step is the **global bound**. The [proof](PROOF.md) shows that no graph with seven vertices and eleven edges succeeds more than 101 times. In fact, one of the following two rows bounds its counts at every survivor size simultaneously.

| Extra edge | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Successes | Vertex connectivity |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A–1 | 7 | 11 | **25** | 30 | 20 | 7 | 1 | **101** | 2 |
| 1–2 | 7 | 11 | 22 | 30 | **21** | 7 | 1 | 99 | **3** |

Restoring B–2 ties A–1 by symmetry. Only 1–2 raises vertex connectivity. The optimal choice switches at $`p=(3-\sqrt{3})/2`$, about 63.4% survival.

## Check it

From the repository root, run

```sh
python -B results/vertex-reliability/verify.py
cd lean
lean -s 65536 -M 6500 -j 1 Discoveries/Seven.lean
```

- [Lean](../../lean/Discoveries/Seven.lean) proves the counterexample at ½ and the two simultaneous profile bounds. It packs all $`2^{21}`$ labeled graphs into Boolean truth tables and checks the result in the kernel.
- [Python](verify.py) checks the [certificate](seven.json), all eleven insertions, the spectra and the smaller cases. Of 352,716 labeled graphs with eleven edges, 343,140 are connected and 651 attain 101. [How the enumeration works](census.py).
- [Minimality](MINIMALITY.md), [the exact switch](PROOF.md#an-exact-switch) and [the spectral analysis](SPECTRAL.md) have written proofs. The seven-vertex example minimizes both the vertex count and the starting edge count under the no-leaf assumption for $`0<p<1`$.

[Back to the catalogue](../../CONTENTS.md)
