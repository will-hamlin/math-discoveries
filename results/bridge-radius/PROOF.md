# Proof

[Result](README.md) · [Sources](SOURCES.md)

Let $`k\ge3`$. Take two disjoint copies of $`K_k`$. In each copy choose vertices $`a,b`$, delete the edge $`ab`$ and call the other $`k-2`$ vertices $`C`$. Join $`a`$ to its counterpart $`a'`$ by an edge. Call the graph $`G_k`$.

## Distances

A vertex $`a`$ reaches $`a'`$ in one step, $`C'`$ in two and $`b'`$ in three. Vertices of $`C`$ need one more step than $`a`$, and $`b`$ needs two more, because every path between the halves uses $`aa'`$. The eccentricities of $`a,C,b`$ are $`3,4,5`$. So the radius is 3 and the diameter is 5.

## An upper bound on the index

For every graph on $`n`$ vertices without isolated vertices,

```math
R\le\frac12\sum_{uv\in E}\left(\frac1{d_u}+\frac1{d_v}\right)=\frac n2 .
```

Hence $`R(G_k)\le k`$.

## A lower bound on the second eigenvalue

Put weights $`27,28,29`$ on $`a,b,C`$ in one half and zero on the other half. Do the same with the halves exchanged. For the combination with coefficients $`\alpha,\beta`$ the squared norm is $`(841k-169)(\alpha^2+\beta^2)`$. The adjacency form is

```math
Q(\alpha^2+\beta^2)+2\cdot27^2\alpha\beta,
\qquad Q=29^2(k-2)(k-3)+2\cdot29\cdot55(k-2).
```

The last term is at least $`-729(\alpha^2+\beta^2)`$. By the min–max principle on this plane,

```math
\lambda_2\ge\frac{Q-729}{841k-169}=k-\frac{846k+2063}{841k-169}.
```

## The comparison

For $`k\ge29`$,

```math
5491(841k-169)-5000(846k+2063)=387931(k-29)+7020>0,
```

so $`\lambda_2>k-5491/5000`$. The series for $`2\operatorname{artanh}(1/2)`$ has positive terms, and its first five give

```math
\frac{5491}{5000}<\frac{88583}{80640}=\sum_{j=0}^4\frac1{(2j+1)4^j}<\log3 .
```

Therefore $`\lambda_2>k-\log3\ge R-\log r`$. ∎

**Why these weights?** In the vector that changes sign between the halves, $`a`$ loses one contact inside its clique and sees one negative contact across the bridge, while $`b`$ loses one contact. Lowering their weights by two and one from 29 accounts for this. Equal weights work only from $`k=31`$.

## Smaller members of the family

Counting edges by degree gives

```math
R=k-2+2\sqrt{\frac{k-2}{k-1}}+\frac1{k-1}.
```

On vectors that change sign between the halves and are constant on $`C`$, the eigenvalue equations have characteristic polynomial

```math
P_k(x)=x(x+1)(x-k+3)-(2x+1)(k-2),
```

which has exactly one positive root by Descartes’ rule of signs. That root is $`\lambda_2`$. The remaining sign-changing directions give the eigenvalue $`-1`$, and the symmetric part differs from the sign-changing part by a positive rank-one term, so interlacing puts this root second. Evaluating $`P_k`$ at $`R-\log3`$ with exact bounds shows that the inequality holds for $`3\le k\le28`$. The [checker](verify.py) does this. This paragraph is not part of the Lean proof.

## The limit

Two bounds pin down $`R-\lambda_2`$ for large $`k`$. The estimates above give $`R-\lambda_2\le(846k+2063)/(841k-169)`$, and equal weights give the sharper $`R-\lambda_2\le1+3/k`$. The source paper’s Theorem 31 gives $`R-\lambda_2>1`$. So $`R-\lambda_2\to1`$ and the violation tends to $`\log3-1`$.
