# Both spectral rules select the same edge

In the [seven-vertex example](PROOF.md), maximizing vertex connectivity singles out $`12`$. So do both spectral choices studied by [Oliveira, Pinheiro Junior and de Moura Brito, §§3.1.1–3.1.2](https://link.springer.com/article/10.1007/s12597-026-01151-9). This is an exact statement. Rounding, arbitrary eigenvector signs and tie-breaking have no effect. A heuristic can of course miss an optimum on a particular input. The mathematical assertion contradicted by the example is the stated **necessity** of maximizing vertex connectivity.

## The calculation on seven vertices

Write $`L=D-A`$ for the Laplacian and $`\alpha`$ for its second-smallest eigenvalue. Using the order $`A,B,C,1,2,3,4`$, put $`g=(1+\sqrt5)/2`$. A Fiedler vector of the base $`X`$ is

```math
              (1,-1,0,-g,g,0,0).
```

The one-dimensional eigenspace for $`\alpha(X)=(5-\sqrt5)/2`$ is spanned by this vector. The largest absolute coordinate difference is attained only on $`12`$. It remains the largest when the vector is normalized.

For a direct check, put $`h(t)=t^3-12t^2+44t-49`$. The Laplacian characteristic polynomials are

```math
\begin{aligned}
 \det(tI-L_X)&=t(t-3)(t^2-5t+5)h(t),\\
 \det(tI-L_W)&=t(t-3)(t^2-7t+11)h(t).
\end{aligned}
```

For $`z\ge0`$, $`h(2-z)=-1-8z-6z^2-z^3<0`$, and the smaller root of $`t^2-7t+11`$ is $`(7-\sqrt5)/2>2`$. Thus $`\alpha(W)>2`$. The [verifier](verify.py) checks the polynomial identities by integer determinants.

Every other insertion leaves a degree-two vertex. Put zero on its two neighbors, a constant on the vertex and a second constant on the other four vertices so the vector is nonzero and sums to zero. Every edge contributing to its Laplacian energy meets one of the two zero coordinates. The energy is at most twice its squared norm. By the minimum Rayleigh quotient on the zero-sum subspace, $`\alpha\le2`$ for every other choice. Hence $`12`$ uniquely maximizes $`\alpha`$.
