# The dense endpoint

[Main proof](PROOF.md#3-reserve-the-induced-subgraph) · [Flow criterion](FLOW.md#fractional-criterion) · [Finite cut checks](cuts.py)

**Lemma.** Let $`3\le a\le s\le y`$. Use $`a`$ first-row cells $`X_i`$ of balanced sizes $`x_i`$ summing to $`s`$, in increasing order. Let the second-row cells $`Y_i`$ have balanced sizes $`y_i`$ summing to $`y`$, in decreasing order. There is a fractional graph of degree $`y`$ with each column a clique and no edges between distinct first-row cells.

We work in the **complement**. The target degree is $`r=s-1`$. Vertices in the same column must be nonadjacent. Put in every edge between different first-row cells. A vertex of $`X_i`$ now needs $`x_i-1`$ more edges, while every second-row vertex needs $`r`$.

If $`y=s`$, also fill all pairs of different second-row cells. Pair each $`X_i`$ with a $`Y_j`$ of equal size with $`j\ne i`$. To arrange this, pair cells of each size separately. If the size occurs once in each row, the two positions differ by the opposite sorting of two distinct sizes. For a repeated size, swap the partner of any fixed index with another partner of that size. This removes the fixed index without creating a new one. Between paired cells put all edges except a perfect matching. This supplies exactly the required degrees.

Henceforth $`y>s`$. Let

```math
u=\lfloor s/a\rfloor,\quad L=\lceil y/a\rceil,\quad
E_i=x_i(x_i-1),\quad E=\sum_i E_i .
```

The host of residual pairs has the [two-row form](FLOW.md). A cell $`X_i`$ has demand $`E_i`$ and a cell $`Y_i`$ has demand $`r y_i`$. An allowed cell pair has capacity the product of its sizes. The following bounds will be useful.

```math
x_i-1\le u\le y_j,\qquad L\le y/2,\qquad y-y_i\ge x_i-1. \tag{2}
```

## 1. Reducing the cuts

For a set $`S`$ of cells, the right side of [the cut criterion](FLOW.md#fractional-criterion) counts the full capacity to $`S`$ from each cell in $`S`$, and the smaller of demand and capacity to $`S`$ from each other cell. We must show this covers the demand of $`S`$. Put $`J=\{j:Y_j\in S\}`$.

If $`J`$ is empty, the total capacity to $`S`$ at $`Y_j`$ is at most $`y_j(s-x_j)\le r y_j`$. It is therefore counted in full. Each selected $`X_i`$ receives at least $`E_i`$ by (2).

Suppose $`J`$ contains some $`j\ne i`$. Adding $`X_i`$ to the selected set increases the right side by at least $`x_i y_j\ge E_i`$ from the already selected $`Y_j`$ alone. No other contribution decreases. Thus the only sets still needing a check are

- a nonempty set of second-row cells alone,
- a pair $`\{X_j,Y_j\}`$ from the same column.

## 2. Two or more second-row cells

Let $`S=\{Y_j:j\in J\}`$, $`|J|\ge2`$, and write $`q=\sum_{j\in J}y_j`$ and $`h=y-q`$. Every first-row demand contributes in full by (2). The remaining inequality is exactly

```math
qr\ \le\ E+\sum_{j\in J} y_j(q-y_j)+h\min(r,q). \tag{3}
```

**A bound for the full second row.** For balanced cell sizes of total $`m`$, let $`T(m)`$ be the number of pairs from different cells. Then $`T(m+1)-T(m)=m-\lfloor m/a\rfloor`$ by adding to a smallest cell. For $`m\ge s`$, twice this difference is at least $`r`$. Hence

```math
\sum_j y_j(r-y+y_j)=yr-2T(y)
\le sr-2T(s)=E. \tag{4}
```

The integer factors $`r-y+y_j`$ differ by at most one. They cannot include both a positive and a negative value. Since $`E\ge0`$, (4) therefore also bounds the sum over **any subset** of indices.

**If $`q\le r`$**, moving the last term of (3) to the left gives precisely this subset bound. If $`h=0`$, (3) follows from (4) directly.

**Suppose $`q>r`$ and $`h>0`$.** If $`h\ge L`$, the internal contribution is at least $`q(q-L)`$. This covers $`r(q-h)`$ since $`q\ge L`$ and $`q>r`$.

It remains to consider $`0<h<L`$. The omitted cells each have size at least $`L-1`$, so exactly one cell is omitted and $`h=L-1`$. In particular $`q\ge2h`$. Write $`z=q-r\ge1`$. Replacing every selected size in the factor $`q-y_j`$ by its upper bound $`h+1`$, the internal contribution plus $`hr`$ exceeds or equals $`qr`$ plus

```math
q(q-h-1)+hr-qr=(z-1)q-zh .
```

This is nonnegative for $`z\ge2`$. For $`z=1`$ the deficit is at most $`h`$. If a selected cell has size $`h`$, its actual contribution improves the bound by $`h`$. Otherwise $`s=q=(a-1)(h+1)`$ and the first row more than covers the deficit, since

```math
E\ge 2\sum_i(x_i-1)=2(s-a)=2((a-1)h-1)\ge h.
```

## 3. One second-row cell

Take $`S=\{Y_j\}`$ and write $`v=y_j`$. The criterion becomes

```math
vr\le E-E_j+(y-v)\min(r,v). \tag{5}
```

For $`v\ge r`$ this holds by $`y\ge2v`$. Otherwise put $`t=y-s\ge1`$. We need $`v(v-1-t)\le E-E_j`$. We have $`E-E_j\ge(a-1)u(u-1)\ge2u(u-1)`$.

If $`v\le u+1`$, then $`v(v-1-t)\le (u+1)(u-1)\le2u(u-1)`$, using the trivial bound zero when the factor is negative. Otherwise write $`v=u+1+b`$ with $`b\ge1`$. From $`v\le\lceil(s+t)/a\rceil`$ and $`s\le au+a-1`$ it follows that $`t\ge a(b-1)+2\ge2b`$. Therefore

```math
v(v-1-t)\le (u+1+b)(u-b)
=u(u+1)-b(b+1)\le 2u(u-1).
```

The last inequality uses $`(u-1)(u-2)\ge0`$ for positive integers $`u`$.

## 4. Both cells of one column

Finally take $`S=\{X_j,Y_j\}`$. With $`v=y_j`$ the required inequality is

```math
vr+E_j\le E-E_j+(y-v)\min(r,v+x_j).
```

If $`v+x_j\le r`$, use (5) and $`x_j(y-v)\ge E_j`$. Otherwise we need $`2E_j-E\le (y-2v)r`$. On the left,

```math
2E_j-E\le u(u+1)-(a-1)u(u-1)\le u(3-u)\le 2 .
```

On the right, $`r\ge2`$, and $`y-2v\ge1`$ except possibly when $`y=4`$ since $`v\le\lceil y/3\rceil`$ and $`y>s\ge3`$. In that exception $`s=a=3`$ and $`E=0`$.

This verifies every cut. Spread the resulting fractional cell totals uniformly over the individual pairs, then take the complement to obtain the desired graph of degree $`y`$.
