# Auxiliary twists and the one-sided Hecke zero criterion

The inherited `New.LFunction_ne_zero_of_primeRemainder_le` selects one
prime $d$ in its prescribed invertible residue class, with $d\equiv7\bmod 8$
and $d$ coprime to the character modulus. For a test point $\rho$ with
$\operatorname{Re}\rho>\beta>1/2$, its call to
`exists_entireL_quadTwist_ne_zero` removes every twisted zero in
$\operatorname{Re}s\geq\beta$, $|\operatorname{Im}s|\leq|\operatorname{Im}\rho|$.
The argument then uses nonnegative untwisted zero orders divided by
$\varphi(q)s(1-s)$ as the residues of the continued remainder transform.
That quotient is nonnegative at real points in $(\beta,1)$. On the real
axis from $1$ onward the residue vanishes. The eventual upper bound on
the remainder and this real sign are the hypotheses passed to
`New.IsPolar.landau`. The proof finally uses the sum of nonnegative
orders at $\rho$ to remove a zero of any one of the original factors.
[Dirichlet zero criterion](../src/New/Reduction/Zeros/Criterion.lean)
[Auxiliary prime selection](../src/Lib/Analytic/QuadraticTwist.lean)
[Landau lemma](../src/Lib/Analytic/Landau.lean)

## The field-independent sign argument

Tau Ceti represents the first Riesz remainder of a finite family by
`finsuppRieszRemainder`. Conjugation of inverse characters makes the
inverse-paired family real. The library gives continuity and absolute
Mellin integrability for $\operatorname{Re}s>1$, with a growth bound
$O(y^\sigma)$ at every $\sigma>1$. That growth bound alone does not
give the $O(y)$ hypothesis in `New.IsPolar`, which is applied there to
the remainder in logarithmic coordinates.

`ERH.ne_zero_of_twistedRieszRemainder_le` instead applies Tau Ceti's
one-sided Landau theorem directly to $u\mapsto R(e^u)$ and its Laplace
transform. Its hypotheses require the exact transform on
$\operatorname{Re}s>1$ and an eventual upper bound $R(y)\le C y^\beta$.
For a difference of continued Riesz transforms, each individual
transform is analytic at $1$. At a real $x\in(\beta,1)$ a zero of
order $m>0$ of the original function gives a simple pole with positive
residue $m/[x(1-x)]$. The auxiliary transform is analytic there if the
auxiliary function is regular and nonzero in the test rectangle.
Thus a real pole of the difference has positive residue, which
excludes it from being Landau's rightmost pole. The same auxiliary
nonvanishing prevents cancellation at $\rho$.
[Checked one-sided criterion](../src/ERH/TwistedRieszCriterion.lean)

## The cubic inducing characters

For a primitive cubic character $\psi$ of a quadratic resolvent $F$,
try the primitive character $\xi_d$ attached to
$\psi\,(\chi_d\circ\mathrm{N}_{F/\mathbf Q})$, where $\chi_d$ is the
rational quadratic character and $d$ is chosen away from the ramified
places of the inducing extension. Odd conjugation exchanges $\psi$
and $\psi^{-1}$ and fixes the pulled-back quadratic character. The
corresponding inverse-paired remainder places weights $1/2$ on
$\psi,\psi^{-1}$ and $-1/2$ on $\xi_d,\xi_d^{-1}$. Lean checks that
the resulting real remainder is
$\operatorname{Re}R_\psi-\operatorname{Re}R_{\xi_d}$ using the pinned
inverse-pairing API. The imaginary example $X^3-2$ at $p=7$ and the real
example $X^3-4X-1$ at $p=3$ have two ideals of the same norm with
distinct cubic weights. Multiplying both weights by a quadratic twist
unramified at $p$ preserves this distinction. The Dirichlet
twist-selection theorem therefore has no Dirichlet input character
representing this cubic factor by norm pullback.
[Worked S₃ obstruction](erh-symmetric-three.md#test-of-the-inherited-quadratic-twist)

The proof needs the following data for each fixed inducing extension
and each nontrivial cubic $\psi$. For every $\beta\in(1/2,1)$ and
$H\geq0$, choose a single admissible $d$ and prove all three assertions
for that choice.

- $L_F(\xi_d,s)\ne0$ for every $s$ with
  $\beta<\operatorname{Re}s<1$ and $|\operatorname{Im}s|\le H$.
- The Laplace transform of the proposed real, inverse-paired remainder
  at $e^u$ equals the difference of the two continued Riesz transforms
  on $\operatorname{Re}s>1$. The pinned individual Riesz identity
  uses the meromorphic order and logarithmic-derivative finite part
  at $1$. To identify it with the library's nontrivial-character
  remainder, check order zero at $1$ and identify the finite part with
  the ordinary logarithmic derivative there. Transport by odd
  conjugation must also account for the ramified Euler factors of
  the primitive twists.
- There is a constant $C$ such that $R(y)\le C y^\beta$ for all
  sufficiently large $y$. The constant and threshold may depend on
  the field, character, exponent, and chosen twist.

The first new arithmetic input is the existence of such a twist with
the required rectangle free of zeros. The one-sided remainder estimate
is a separate input for the same twist. The Lean S₃ test checks that
these exact analytic and arithmetic hypotheses imply Hecke GRH for
the inducing factor via completed Dedekind reflection.
[Lean family and S₃ checks](ERHHeckeTwistChecks.lean)
