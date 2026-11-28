# The first Dedekind Riesz remainder for abelian fields

Let $E/\mathbf Q$ be finite abelian. For each Galois character $\psi$,
let $\eta_\psi$ be the associated primitive rational ray class character.
The trivial bundle gives $\zeta_{\mathbf Q}$. Each nontrivial bundle
gives a Dirichlet $L$-function regular and nonzero at $1$.

On a punctured neighborhood of $1$, the abelian factorization continues
to hold after clearing the pole in both Dedekind zeta factors. The
resulting identity is analytic at $1$. Its logarithmic derivative there
gives

$$
\gamma_E=\gamma_{\mathbf Q}+
 \sum_{\psi\ne1}\frac{L'(1,\eta_\psi)}{L(1,\eta_\psi)}.
$$

Here $\gamma_E$ is the Euler–Kronecker constant. This supplies the
finite part at $1$ in the Riesz transform. On $\operatorname{Re}s>1$,
the logarithmic derivatives of the zeta product add and the pole
order comes from the trivial factor. The continued Riesz transform
therefore equals the finite sum of the transforms of the primitive
factors, with their main terms included.

Both sides are continuous on $[1,\infty)$ and have absolutely
convergent Mellin integrals on $\operatorname{Re}s=2$. Mellin
uniqueness gives $R_E(y)=\sum_\psi R_{\eta_\psi}(y)$ on that ray.
Summing the bounds for the individual rational ray class characters gives

$$
|R_E(y)|\le C_E\sqrt y\qquad(y\ge1),
$$

with $C_E$ the sum of the finitely many factor bounds. The final
theorem is independent of the universe of the number field. It uses
invariance of the first Riesz remainder under rational algebra
isomorphism. The worked file checks $\mathbf Q$ and
$\mathbf Q(\zeta_5)$.
[Abelian bound](../src/ERH/AbelianRieszBound.lean)
[Worked checks](ERHAbelianRieszChecks.lean)

This establishes the abelian control for the smoothed criterion.
The fieldwise estimate without smoothing and the corresponding
smoothed estimate over general nonabelian fields remain separate
proof obligations.
