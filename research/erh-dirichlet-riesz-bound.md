# Square-root bounds for the rational Riesz remainders

Fix a primitive Dirichlet character $\chi$. Its first Riesz remainder
subtracts the main term from the $\chi(n)\Lambda(n)$ sum with ramp
$y/n-1$ for $n\le y$. The main term for the trivial character is
$y\log y-(1+\gamma)y$. For a nonprincipal character it is
$-yL'(1,\chi)/L(1,\chi)$.

The pinned prime-side and zero-side formulas have the same upper Mellin
integral on $\operatorname{Re}s>1$. Each side is continuous on
$[1,\infty)$ and absolutely integrable against the Mellin kernel on
the line $\operatorname{Re}s=2$. Mellin uniqueness on that line proves
equality for every $y\ge1$, including the endpoint.

The inherited Dirichlet GRH theorem bounds the completed-zero part
by $A_\chi\sqrt y$. The negative gamma poles give a bounded
contribution. The remaining origin term is constant for conductor
one and at most logarithmic for the other primitive characters.
The resulting estimate is

$$
|R_\chi(y)|\le C_\chi\sqrt y\qquad(y\ge1).
$$

The constant depends on the fixed primitive character. Its existence
uses the already established zero location for rational Dirichlet
functions. The prime coefficients and main terms agree with the
primitive ray character presentation over $\mathbf Q$, so the same
estimate holds for all of those rational factors, including the
Dedekind zeta factor over $\mathbf Q$.
[Checked bound](../src/ERH/DirichletRieszBound.lean)

For a specified finite abelian extension, the next step is to
identify its Dedekind Riesz remainder with the sum of the remainders
of its rational primitive factors. This requires additivity of the
Mellin expression, including its normalization at $1$. The resulting
constant can depend on the field through its finitely many factors.
The cubic inducing factors of S₃ have a quadratic base. The local
tests at $7$ and $3$ show why a rational Dirichlet factor cannot
provide their character weights by norm pullback.
[Abelian factorization](../src/ERH/AbelianFactorization.lean)
[S₃ comparison](erh-symmetric-three.md#test-of-the-inherited-quadratic-twist)
