# How 41 columns certify every later column

The first square of the top row is poison. Each safe bite shortens one row and caps each row below it at the new length. A losing board has no safe move to another losing board.

Use columns $q$ and rows $r\le q$ as in the [2005 paper on three-row Chomp](https://research.tue.nl/files/1993931/624288.pdf#page=6). Define $f(q,r)$ to be the unique positive $p$ for which the board $[p,\min(p,q),\min(p,r)]$ is losing. Write $D(q)=f(q,q)$. The [game definitions](../chomp-growth/lean/Game.lean) prove existence, uniqueness and $f(q,r)>r$.

## The rule we need

If $r<y<f(q,r)$ then $y$ must occur in one of two places.

* In an earlier column as $f(t,\min(r,t))$ with $t<q$.
* In the same column as $f(q,s)$ with $s<r$.

Indeed the board with top length $y$ has a winning bite. A cut in the top row would give a second value at $(q,r)$. The two remaining cuts give the listed possibilities. Also, if $f(q,r)\le q$, this entry remains unchanged in all later columns of that row by the capped definition.

## A general way to bound the table

Fix a cutoff $N$ and a nonnegative integer $u<N$. For each $r<N$ choose an integer $b_r\ge0$. For $r\ge N$ put $b_r=r-u$. Check the following finite requirements.

1. Each $b_r$ with $r<N$ is below $N-u$, and $D(r)<2N-u$ for $r<N$.
2. For each row $r<N$ with $f(N-1,r)\ge N$, require $b_r>0$, $b_s<b_r$ for every $s<r$, and $f(t,\min(r,t))<N+b_r$ for all $t<N$. A row already constant can take offset zero.

Then for all $q\ge N$ and $r\le q$,

$$
f(q,r)\le q+b_r.
$$

To prove this, induct on $q+r$. An already constant row satisfies the conclusion immediately. Otherwise the conditions in step 2 hold, also when $r\ge N$ because the old history then consists of diagonal values and the new offsets increase by one at every step. If $f(q,r)>q+b_r$, apply the rule to $y=q+b_r>r$. A previous entry from a column below $N$ is too small by step 2. In a column $N\le t<q$ the induction bound is at most $t+b_r<y$, since the earlier row index is at most $r$. A smaller row in the same column gives at most $q+b_s<y$. All the possibilities fail.

The finite check is particularly simple. For each row still active, take one more than the maximum of zero, all earlier offsets, and the largest historical value in that row minus $N$. This is the smallest positive choice satisfying step 2 after the previous rows have been fixed. [Envelope.lean](lean/Envelope.lean) proves the general implication for any supplied offsets.

## Applying the bound

Take $N=41$, $u=10$. The offsets starting at row zero are

```text
 1  0  2  0  0  4  0  5  0  6
 0  7  0  0  9  0  0 11  0 12
 0  0 14  0 15  0 16  0 17 18
19 20 21 22 24 25 26 27 28 29 30
```

They pass steps 1 and 2 and satisfy $b_r+10\le r$ for all $r\ge25$. Hence $f(q,r)+10\le q+r$ there for $q\ge41$. Checking the initial triangle also gives this inequality whenever $r\ge25$ and either $q\ge38$ or $f(q,r)\ge64$. Directly, $D(37)=64$ and $D(36)=63$. This proves the diagonal estimate and locates the last exception.

The initial 861 entries are in [Table41.lean](lean/Table41.lean). Each integer encodes a column, with 12 bits per value. [FiniteTable.lean](lean/FiniteTable.lean) proves that the checker determines the actual table. For a value below $q$, the checker requires the corresponding constant-row start. Otherwise it checks that the previous column has no earlier freeze, that the proposed value is absent from both lists in the rule, and that all smaller positive candidates from $q$ upward occur there. Values below $q$ could only come from an earlier freeze. The proof then uses the game rules to exclude a different true value. The source data are checked by the kernel. [Ten.lean](lean/Ten.lean) verifies the offsets and boundary cases.

## Why all eleven persist

Only rows $r<25$ can qualify when the top length is at least 64 and $q+r<p+10$. The initial triangle has $f(q,r)<64$ there. For $q\ge41$ the zero offsets in this range belong to constant rows whose values are below 41. Each positive offset $b_r$ passes two additional checks.

* At column 40 its value is at least 41.
* Every label in $[41,41+b_r)$ already occurs at some $(t,r)$ with $r\le t<41$.

We claim $f(q,r)=q+b_r$ forever after column 40. Induct on $q$. A value below $q$ would have already frozen at the previous column. Every candidate in $[q,q+b_r)$ occurred earlier, either in the checked interval or at column $y-b_r$ for the proposed label $y$. Repeating that label would allow a move between two losing boards. The upper bound leaves exactly $q+b_r$.

The eleven positive offsets on rows below 25 give the [displayed list](README.md). Each has $r<b_r+10$ and $b_r\le15$, so each gives an eligible board for every $p\ge64$ by setting $q=p-b_r$. For any smaller bottom-row limit than 25 in the exclusion theorem, $[64,49,24]$ is a counterexample. For a middle-row limit of 37, $[63,37,35]$ is a counterexample. [Eleven.lean](lean/Eleven.lean) proves both directions of the classification and the exact count.
