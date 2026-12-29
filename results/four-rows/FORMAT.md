# Reading the four-row certificates

Both files describe losses for the player to move. Neither file is a
list of sampled outcomes. The [proof guide](PROOF.md) explains why
the attacks and responses suffice.

## Python

Each [pattern](patterns.txt) is three hexadecimal numbers for the hidden
squares, marks and ports. Bit $4c+r$ is row $r$, column $c$, both
zero-based. The low digit represents the left column. The lowest bit of
a digit is the top square.

Each pattern consumes one line of [replies](replies.txt) per sample.
For a full hidden end column free of ports, try 0 and 5 extra columns.
Otherwise use just 0. The left choice is the outer loop. Within one
sample, visit subsets of the marks in decreasing mask order, including
zero. For each, visit subsets of the ports it has not exposed, again
in decreasing order. Skip the all-empty attack and any attack giving
away a spare. Each other attack consumes one hexadecimal mask, the
ordinary response. A dash denotes an empty list. The checker derives
the reductions itself.

## Lean

[The strategy](lean/strategy.txt) uses decimal integers. Bit $5c+r$
is row $r$, column $c$. Bit $5c+4$ remains empty so that shifting by
one bit never creates a vertical edge from one column to another.

The first line is the pattern count. The next lines give one pattern
each, in order from index zero. A line contains five numbers.

| Field | Meaning |
| --- | --- |
| $W$ | Hidden squares |
| $B$ | Marks |
| $E$ | Ports |
| $a$ | Zero for fixed width, otherwise the first bit of the next column |
| $s$ | Number of samples, 1 or 2 |

The remaining lines describe these samples in pattern order. With one
sample, verify the position with the specified growth parameter. With
two, first verify it as fixed. Then append five hidden columns and
verify the new position with growth parameter $a+25$.

Each sample begins with the number of decision bits and their indices.
Read the remaining words as a complete binary tree in depth-first
order, visiting the absent child before the present child. At a leaf
the chosen bits intersected with $B$ give the marks taken, and those
intersected with $E$ give extra exposures. The verifier requires the two
sets of possible bits to be disjoint, and checks that every bit has
been processed. It does not rely on the parser for coverage.

Each leaf begins with the response mask. Zero is valid only for the
null attack or a spare. A nonzero response is followed by a prefix
expression describing how to reduce the resulting position. Names in
the following table stand for integers or further expressions.

| Code | Instruction |
| --- | --- |
| `0` | No marks and no ports remain. |
| `1 i m d` | Use pattern $i$, add $m$ five-column blocks and shift by $d$ bits. Check the masks and compatibility of all further growth. |
| `2 q` | Remove isolated traps and their adjacent marks, then use $q$. |
| `3 u i q` | Delete the private hidden leaf mask $u$ and its sole neighbor at index $i$, then use $q$. |
| `4 w b p q` | Split off the hidden mask $w$ and marks $b$. The remaining part inherits any further growth. |
| `5 w b p q` | As above, with growth passed to the first part instead. |

In a split, $p$ proves the first part and $q$ the rest. The verifier
computes the ports of each and checks the boundary conditions itself.
The catalog is a balanced tree. An index is read low bit first, taking
the left child for 0. Every leaf is proved before the induction can
close. The result uses explicit equalities between the selected patterns
and the actual openings or second moves.
