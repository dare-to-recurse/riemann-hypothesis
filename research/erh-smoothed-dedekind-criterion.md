# A one-sided criterion for the first Dedekind Riesz remainder

Let $R_K(y)$ be the first Riesz sum of the norm coefficients of the
ideal von Mangoldt function with $y\log y-(1+\gamma_K)y$ subtracted,
where $\gamma_K$ is the Euler–Kronecker constant. Its normalized
logarithmic-coordinate form is $R_K(e^v)e^{-v}$. This is the
normalization used by the Landau step in the completed Dirichlet proof.

The exact upper Mellin transform of $R_K$ is

$$
\frac{s\gamma_K+(s-1)-
 \bigl(\zeta'_K(s)/\zeta_K(s)+1/(s-1)\bigr)}{s(s-1)}
\quad(\operatorname{Re}s>1).
$$

The pinned Mertens estimate gives $R_K(y)=O_K(y)$ for $y\ge1$.
The normalized remainder is real and continuous, and its growth
satisfies the inherited Landau lemma's hypotheses. Its continued
transform is analytic at $1$. At a nonzero critical-strip zero
$\rho$ of $\zeta_K$ of multiplicity $m$, the transform has residue
$m/[\rho(1-\rho)]$. That residue is nonnegative at real points
between $0$ and $1$. It vanishes at real points from $1$ onwards.

If $R_K(y)\le C y^\beta$ eventually, the normalized remainder
satisfies the one-sided bound $C e^{(\beta-1)v}$. The inherited
Landau lemma forces all residues with $\operatorname{Re}\rho>\beta$
to vanish. Applying the statement at exponents $1/2+\epsilon$ for
every $\epsilon>0$ excludes right-strip zeros. The completed
Dedekind functional equation gives the corresponding left-strip
conclusion.
[Checked criterion](../src/ERH/DedekindRieszCriterion.lean)
[Inherited Landau lemma](../src/Lib/Analytic/Landau.lean)

For each fixed finite abelian extension of $\mathbf Q$, the
square-root Riesz bound supplies the required upper bound for every
positive exponent loss. The worked file checks the full implication
for arbitrary universes. The smoothed bound for a general
nonabelian number field remains the arithmetic hypothesis.
[Abelian application](ERHDedekindRieszCriterionChecks.lean)
