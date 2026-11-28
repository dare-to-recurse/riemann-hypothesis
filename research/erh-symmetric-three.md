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
