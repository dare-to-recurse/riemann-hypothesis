# S₃ extensions and cubic fields

Issue #14 uses an explicit equivalence of the Galois group of a sextic
extension over ℚ with the permutations of three points.
[`ERH.SymmetricThreeFields`](../src/ERH/SymmetricThreeFields.lean) takes the
fixed field of the alternating subgroup and the fixed field of a point
stabilizer. The fields have degrees two and three, respectively. The
quadratic field is Galois over ℚ, the cubic field is nonnormal, and the
sextic extension over the quadratic field is cyclic of degree three.

[`ERH.SymmetricThreeCharacters`](../src/ERH/SymmetricThreeCharacters.lean)
uses Tau Ceti's standard character to prove the regular decomposition and
identify the induction of each nontrivial alternating character. It also
checks the character of the three-point action and the swap of the two
nontrivial alternating characters by odd conjugation. Tau Ceti's
`char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation`
identifies the same three-point character with the induction from a point
stabilizer.

[`ERHSymmetricThreeChecks.lean`](ERHSymmetricThreeChecks.lean) labels the
roots of `X³ − 2` and identifies the fixed fields using that labeling.
The cubic field adjoins the chosen root. The quadratic field adjoins a
square root of the polynomial discriminant `−108`, and scaling it by
`1/6` identifies the field with ℚ(√−3).

## Fixed-field Euler factors

For a base prime, decomposition orbits on the Galois coset space index the
primes of the fixed field. Frobenius acts on the inertia orbits, with a
cycle of length equal to the corresponding residue degree. The reversed
characteristic polynomial of this permutation gives the local Euler
denominator. Passing to inertia invariants preserves the additive
permutation-character identity, so the resulting Euler products include
the ramified primes.
[Fixed-field Euler factors](../src/ERH/FixedFieldEulerProduct.lean)

The regular, alternating-subgroup and point-stabilizer actions give the
required fixed-point count relation for S₃.
[Permutation character relation](../src/ERH/SymmetricThreeCosets.lean)

## Continued zeta products

Let $E/\mathbf Q$ be the sextic extension, $F$ its quadratic resolvent, and
$C$ a nonnormal cubic subfield. For either nontrivial character of
$\operatorname{Gal}(E/F)$, let $\psi$ be its associated primitive ray
character. An odd automorphism reindexes primes of $F$ and transports inertia
and arithmetic Frobenius. It preserves the prime norms and identifies the two
primitive Hecke Euler products, including their ramified factors.
[Conjugation and the sextic product](../src/ERH/SymmetricThreeConjugation.lean)

On $0<\operatorname{Re}(s)<1$, the same $L_F(\psi)$ occurs in both formulas.

$$
\zeta_E(s)=\zeta_F(s)L_F(\psi,s)^2,\qquad
\zeta_C(s)=\zeta_{\mathbf Q}(s)L_F(\psi,s).
$$

The fixed-field Euler factors first give
$\zeta_E\zeta_{\mathbf Q}^{\,2}=\zeta_F\zeta_C^{\,2}$.
The cubic identity cancels $\zeta_F$ on $\operatorname{Re}(s)>1$, where
its Euler product gives a nonzero germ at each point. Both candidate square
roots tend to one along the positive real ray, which determines the sign by
analytic uniqueness. Meromorphic uniqueness then gives the cubic identity
throughout the critical strip, including points where $\zeta_F$ vanishes.
[Cubic product](../src/ERH/SymmetricThreeCubicZeta.lean)

## Ramified factors for `X³ − 2`

Each field has one prime above each of the rational primes 2 and 3.
The verified pairs are the ramification index and residue degree.

| Rational prime | $E$ | $F$ | $C$ |
| --- | --- | --- | --- |
| 2 | $(3,2)$ | $(1,2)$ | $(3,1)$ |
| 3 | $(6,1)$ | $(2,1)$ | $(3,1)$ |

At both places the relative inertia group for $E/F$ has order three.
The nontrivial primitive Hecke character has weight zero at each of these
primes of $F$, so both Hecke Euler factors are one. The norm-four terms
for $E$ and $F$ at 2 agree, and the norm-two term for $C$ agrees with
that of $\mathbf Q$. At 3 all three fields have a norm-three term.
[Worked Lean checks](ERHSymmetricThreeChecks.lean)

## Conditional ERH equivalence

`ERH.S3CubicHeckeGRH` asks for Hecke GRH for every nontrivial character
arising from the cyclic cubic extension of a quadratic resolvent in an
S₃ field. This includes real and imaginary quadratic resolvents. Each
such factor satisfies Hecke GRH if and only if the associated sextic
field satisfies ERH, and likewise for each of its cubic subfields.
The forward implications use the established rational and quadratic
cases. The converse transfers each zero of the Hecke factor to a
zero of the corresponding Dedekind zeta function.
[Restricted Hecke reduction](../src/ERH/SymmetricThreeReduction.lean)

## Prime-ideal cancellation

Fix $E$, its quadratic resolvent $F$, and a nontrivial cubic character.
Write $w(\mathfrak p)$ for the associated primitive ray character's
multiplicative ideal weight, which is zero at primes of its conductor.
The sum for the negative logarithmic derivative is

$$
\Psi_\psi(x)=
\sum_{\substack{m\geq 1,\;\mathfrak p\subset\mathcal O_F\text{ prime}\\
(\mathrm N\mathfrak p)^m\leq x}}
w(\mathfrak p)^m\log\mathrm N\mathfrak p.
$$

The coefficient at a rational prime power $p^j$ is
$\sum_{\mathfrak p\mid p,\ f(\mathfrak p/p)\mid j}
f(\mathfrak p/p)\log p\,w(\mathfrak p)^{j/f(\mathfrak p/p)}$.
This is the norm-regrouped twisted von Mangoldt coefficient.
For $p$ unramified in $E/\mathbf Q$, the degree-one and first-power
contributions come from the following Frobenius classes.

| Frobenius in $\operatorname{Gal}(E/\mathbf Q)$ | Primes of $F$ above $p$ | Coefficient divided by $\log p$ |
| --- | --- | --- |
| Identity | Two of norm $p$ | $1+1=2$ |
| 3-cycle | Two of norm $p$ | $\omega+\omega^{-1}=-1$ |
| Transposition | One of norm $p^2$ | $0$ |

Here $\omega$ is a primitive cube root of unity. For a split rational
prime, the two relative Frobenius elements are conjugate by an odd
permutation and therefore inverse in the cubic Galois group.
All terms with $f(\mathfrak p/p)m\geq 2$ come from $p\leq\sqrt{x}$.
For each $\mathfrak p$ over $p$, summing the absolute values of its
contributions over $m$ costs at most $\log x$, since $|w|\leq 1$.
There are at most two primes of $F$ above each $p$, so these terms cost
$O(\sqrt{x}\log x)$. For the finite set of rational primes ramified in $E$,
the same argument gives $O_E(\log x)$ for their entire contribution.
This allows nonzero weights at ramified rational places where the relative
character is unramified.

Writing $\vartheta_C(x)$ for the sum of $\log p$ over the unramified
rational primes up to $x$ with Frobenius in $C$, this leaves the estimate

$$
\big|2\vartheta_{\{1\}}(x)-\vartheta_{\text{3-cycles}}(x)\big|
  =O_{E,\epsilon}(x^{1/2+\epsilon})
\qquad\text{for every }\epsilon>0.
$$

The error terms above fit this bound for any $\epsilon>0$.
The pinned Chebotarev theorem
`NumberField.Chebotarev.tendsto_frobeniusTheta` cancels the linear terms
because $2(1/6)-(2/6)=0$, yielding $o(x)$ for the signed sum.

Lean proves the implication from the corresponding bound on $\Psi_\psi$
to Hecke GRH. Abel summation identifies $-L'/L$ on $\operatorname{Re}s>1$
with $s\int_1^\infty\Psi_\psi(x)x^{-s-1}\,dx$. A bound at exponent $\beta$
makes the integral holomorphic for $\operatorname{Re}s>\beta$.
Equality of punctured meromorphic germs excludes any zero there since
the logarithmic derivative would have a simple pole. A square-root
bound with arbitrary positive exponent loss gives right-strip
zero-freeness. The sextic product, quadratic ERH, and the completed
Dedekind functional equation then reflect zeros across the strip.
[Mellin criterion](../src/ERH/HeckePrimeSumCriterion.lean)
[S₃ application](../src/ERH/SymmetricThreePrimeSum.lean)

### Test of the inherited quadratic twist

`exists_entireL_quadTwist_ne_zero` chooses one rational quadratic
twist whose continued Dirichlet $L$-functions avoid a prescribed
rectangle $\beta\leq\operatorname{Re}s$, $|\operatorname{Im}s|\leq H$
for every character modulo a fixed $N$. Its hypotheses include
$\beta>1/2$ and a fixed invertible residue class of twisting primes
$d\equiv7\bmod 8$ coprime to $N$. The zero-removal step in the
one-sided criterion uses that exact conclusion.
[Twist selection](../src/Lib/Analytic/QuadraticTwist.lean)
[One-sided Dirichlet criterion](../src/New/Reduction/Zeros/Criterion.lean)

For the imaginary resolvent $\mathbf Q(\sqrt{-3})$, use $X^3-2$ at
$p=7$. For the real resolvent $\mathbf Q(\sqrt{229})$, use
$X^3-4X-1$ at $p=3$. Lean checks both singleton factor-degree
multisets $\{3\}$ and the real resolvent's Galois group and signature.
The primes avoid the polynomial discriminants $-108$ and $229$,
respectively. The Frobenius cycle formula
`TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees`
then gives a 3-cycle at each place. In both cases the two primes
of the resolvent have the same norm and carry different values
$\omega$ and $\omega^{-1}$. Any weight pulled back through the
rational norm is constant on that pair, so no Dirichlet character
can supply this cubic weight through norm pullback.
Multiplying by a quadratic norm twist coprime to $p$ multiplies both
values by the same sign and preserves their inequality.
[Worked Lean checks](ERHSymmetricThreePrimeChecks.lean)

The unitary-weight positivity inequality
`TauCeti.UnitaryIdealWeight.threeFourOne_re_neg_logDeriv_LSeries_nonneg`
is available in both signatures. It bounds a combination of the
trivial, cubic, and squared weights on the convergence half-plane.
The signed degree-one sum above still requires a bound on its absolute
value at exponent $1/2+\epsilon$. Applying the inherited one-sided
argument over $F$ would also require a new family of Hecke twists with
simultaneous zero avoidance in the specified rectangles.

A separate direction is to study the signed Frobenius sum with Riesz
smoothing, using the existing norm-regrouped von Mangoldt transform and
the conjugation of inverse-paired Hecke Riesz Mellin expressions.
For the once-smoothed sum $R_\psi(x)=x^{-1}\int_1^x\Psi_\psi(t)\,dt$,
integration gives $-L'/L=s(s+1)\int_1^\infty R_\psi(x)x^{-s-1}\,dx$
on $\operatorname{Re}s>1$. The next test is whether the signed combination
admits $R_\psi(x)=O_{E,\epsilon}(x^{1/2+\epsilon})$. This would give the
same zero exclusion directly from the smoothed integral.
