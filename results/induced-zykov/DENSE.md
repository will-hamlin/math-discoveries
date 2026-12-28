# The dense endpoint

[Main proof](PROOF.md#3-reserve-the-induced-subgraph) · [Flow criterion](FLOW.md#fractional-criterion) · [Finite cut checks](cuts.py)

**Lemma.** Let $`3\le a\le s\le y`$. Use $`a`$ first-row cells $`X_i`$ of balanced sizes $`x_i`$ summing to $`s`$, in increasing order. Let the second-row cells $`Y_i`$ have balanced sizes $`y_i`$ summing to $`y`$, in decreasing order. There is a fractional graph of degree $`y`$ with each column a clique and no edges between distinct first-row cells.

We work in the **complement**. The target degree is $`r=s-1`$. Vertices in the same column must be nonadjacent. Put in every edge between different first-row cells. A vertex of $`X_i`$ now needs $`x_i-1`$ more edges, while every second-row vertex needs $`r`$.

The same cut argument handles equal and unequal row totals. Let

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

**A bound for the full second row.** Put $`m=\lfloor y/a\rfloor`$. For every integer $`w`$,

```math
w(w-1)\ge 2mw-m(m+1)
```

because $`(w-m)(w-m-1)\ge0`$. Equality holds at every $`y_i`$ since these are $`m`$ or $`m+1`$. Subtracting the corresponding lower bounds for the first row gives

```math
\sum_i y_i(y_i-1)-E\le 2m(y-s)\le y(y-s).
```

Hence

```math
\sum_i y_i(r-y+y_i)\le E. \tag{4}
```

The factors $`r-y+y_i`$ are integers differing by at most one. They cannot include both a positive and a negative value. Since $`E\ge0`$, (4) also bounds the sum over **any subset** of indices.

**If $`q\le r`$**, moving the last term of (3) to the left gives precisely this subset bound. If $`h=0`$, (3) follows from (4) directly.

**Suppose $`q>r`$ and $`h>0`$.** If $`h\ge L`$, the internal contribution is at least $`q(q-L)`$. This covers $`r(q-h)`$ since $`q\ge L`$ and $`q>r`$.

If $`0<h<L`$, the omitted cells each have size at least $`L-1`$, so $`h=L-1`$. Every cell has size $`h`$ or $`h+1`$. In particular $`q\ge2h`$. Write $`z=q-r\ge1`$. Replacing each selected size in the factor $`q-y_j`$ by $`h+1`$, the internal contribution plus $`hr`$ minus $`qr`$ is at least

```math
q(q-h-1)+hr-qr=(z-1)q-zh .
```

This is nonnegative for $`z\ge2`$. When $`z=1`$ the deficit is at most $`h`$. If any selected cell has size $`h`$, it improves the bound by $`h`$. Otherwise at least two cells have size $`h+1`$, so $`y-a=\sum_i(y_i-1)\ge2h`$. Now $`s=q=y-h`$ gives $`E\ge 2(s-a)\ge2h`$.

## 3. One second-row cell

Take $`S=\{Y_j\}`$ and write $`v=y_j`$. The criterion becomes

```math
vr\le E-E_j+(y-v)\min(r,v). \tag{5}
```

For $`v\ge r`$ this holds by $`y\ge2v`$. Otherwise we need $`v(v-1-t)\le E-E_j`$, where $`t=y-s`$.

Suppose $`t=0`$. There is an $`i\ne j`$ with $`x_i\ge v`$. Indeed, if every other $`x_i`$ were at most $`v-1`$, we would have $`x_i\le y_i`$ for all $`i`$, including $`j`$ by balance. Equal totals then force equality in each column. Column $`j`$ would exceed every other column in size by at least two, which is impossible. Thus $`E_i\ge v(v-1)`$ as required.

For $`t\ge1`$, we have $`E-E_j\ge(a-1)u(u-1)\ge2u(u-1)`$. If $`v\le u+1`$, then $`v(v-1-t)\le (u+1)(u-1)\le2u(u-1)`$, using the trivial bound zero when the factor is negative. Otherwise write $`v=u+1+b`$ with $`b\ge1`$. From $`v\le\lceil(s+t)/a\rceil`$ and $`s\le au+a-1`$ it follows that $`t\ge a(b-1)+2\ge2b`$. Therefore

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

On the right $`r\ge2`$. It suffices to consider $`y=2v`$. The other cells have size at least $`v-1`$ and there are at least two, forcing $`v\le2`$. Then $`3\le s\le y`$ gives $`v=2,\ y=4`$. If $`x_j\ge2`$, the column containing $`Y_j`$ has size at least four. The other columns have size at least three, forcing $`n\ge10`$ even though $`s+y\le8`$. So $`x_j=1`$ and $`E_j=0`$.

This verifies every cut. Spread the resulting fractional cell totals uniformly over the individual pairs, then take the complement to obtain the desired graph of degree $`y`$.
