# Eleven losing shapes

Choose any top length $p\ge64$ in three-row Chomp. Let the other rows have lengths $q,r$ with $p\ge q\ge r\ge0$. Allow them **at most nine more squares combined than the top row**, so $q+r\le p+9$.

Exactly **eleven** boards in that range lose for the next player. Here is the whole list, including the two-row game at $r=0$.

| Shorten the middle row by $p-q$ | Use this bottom length $r$ | At width 64 this gives |
| ---: | ---: | :--- |
| 1 | 0 | 64, 63, 0 |
| 2 | 2 | 64, 62, 2 |
| 4 | 5 | 64, 60, 5 |
| 5 | 7 | 64, 59, 7 |
| 6 | 9 | 64, 58, 9 |
| 7 | 11 | 64, 57, 11 |
| 9 | 14 | 64, 55, 14 |
| 11 | 17 | 64, 53, 17 |
| 12 | 19 | 64, 52, 19 |
| 14 | 22 | 64, 50, 22 |
| 15 | 24 | 64, 49, 24 |

Adding one square to each of the top two rows takes the list at width $p$ to the list at width $p+1$. If three nonempty rows are required, delete the first line. The cutoff is sharp. Width 63 allows the extra losing boards $(63,36,36)$ and $(63,37,35)$.

## The diagonal bound

Let $D(q)$ be the unique top length making $[D(q),q,q]$ a losing board. A [public audit of Sheiner's Chomp library](https://github.com/erezsheiner/three-row-chomp/blob/dff3660d25714241db79a414d5a4149c09fbf695/audit/full/CANONICAL-FOUNDATIONS.md#L45) specifically left the following estimate unverified.

$$
D(q)+10\le2q \qquad(q\ge37).
$$

It is true. $D(36)=63$ violates the estimate, and $D(37)=64$ attains equality. More generally, every losing board with $r\ge25$ and either $q\ge38$ or $p\ge64$ satisfies $p+10\le q+r$. This is what prevents a twelfth shape from appearing later.

[Proof](PROOF.md) · [Formal statements](lean/Audit.lean) · [Credit and scope](STATUS.md) · [Related density bounds](../chomp-growth/)

## Reproduce

From the repository root with Python 3.10 or later and Lean 4.33.1, run

```sh
python -B results/eleven/verify.py
python -B results/eleven/replay.py --recheck --negative
```

The first command checks 176,850 boards by direct play and regenerates the 861 entries and 41 offsets in the certificate. The second compiles the proof from source with the Lean standard library, checks file hashes, checks the listed theorems for unexpected axioms, replays the local declarations in the kernel and verifies rejection of a change from 10 to 11 at the same cutoff. Lean checks the finite data using `decide +kernel`. The game definitions and two basic proof modules are shared with the [three-row growth result](../chomp-growth/lean/Game.lean).
