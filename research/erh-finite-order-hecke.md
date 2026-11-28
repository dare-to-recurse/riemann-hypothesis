# Finite-order Hecke characters

The presentation bridge for issue #10 is in
[`ERH.FiniteOrderHecke`](../src/ERH/FiniteOrderHecke.lean).
`ERH.primitiveRayCharacter` uses the pinned conductor, including its real
places. The finite weight is the local uniformizer value outside the conductor
and zero at the other primes. The real places of the conductor have odd sign.
Every Euler denominator deleted on inflation is nonzero on `Re(s) > 0`.
The order identity in Tau Ceti's `Hecke.ChangeModulus` therefore gives the same
critical-strip divisor for every ray presentation.

`ERH.FiniteOrderHeckeGRH` requires that Tau Ceti's canonical function agree
with the defining series on `Re(s) > 1`, as well as the critical-line
predicate for its divisor. This agreement is equivalent to existence of a
whole-plane meromorphic continuation. Both conditions are invariant under
inflation. The trivial character recovers the pointwise Dedekind zeta
statement. Lean checks this and the nontrivial inflation of the modulo-four
character to modulus twelve in
[`ERHFiniteOrderHeckeChecks.lean`](ERHFiniteOrderHeckeChecks.lean).

## Cyclic class fields

`ERH.heckeClassField` applies the pinned global class field correspondence to
the open finite-index kernel, and
`ERH.heckeClassFieldGaloisEquiv` identifies its Galois group with the finite
cyclic image. The faithful character has full order and pulls back to the
original character under arithmetic reciprocity. The construction compares
finite conductor exponents, uniformizer values, and real sign parity with
the local class field description. Its field types are in universe zero,
as required by the pinned global class field correspondence.
[`ERHCyclicClassFieldChecks.lean`](ERHCyclicClassFieldChecks.lean) checks both
the degree-one quotient and the nonfaithful character on the ray class group
of modulus twelve.

## Relative abelian factorization

[`ERH.AbelianArtin`](../src/ERH/AbelianArtin.lean) identifies the conductor of
each Artin pullback with that of its kernel field. At each finite prime, a
character nontrivial on inertia has primitive weight zero. A character
trivial on inertia has the arithmetic Frobenius value of the unramified
kernel field at that prime.

[`ERH.AbelianFactorization`](../src/ERH/AbelianFactorization.lean) computes
the product of Euler factors by passing to the inertia quotient. It proves
the exact relative zeta product on `Re(s) > 1` with the base zeta as its
trivial factor. Meromorphic uniqueness gives the identity at a point of
the open strip when the factors have continuation and are holomorphic
there. The resulting finite product gives both zero transfers, including
simultaneous zeros. Over ℚ the continuation and holomorphy requirements
follow from the Dirichlet comparison. Lean checks the factorization and
both zero transfers on the real cyclic cubic subfield of ℚ(ζ₇) in
[`ERHAbelianFactorizationChecks.lean`](ERHAbelianFactorizationChecks.lean).

## Relation to universal ERH

[`ERH.HeckeEquivalence`](../src/ERH/HeckeEquivalence.lean) proves the
equivalence in issue #13 under `ERH.HasPrimitiveHeckeContinuation` for every
base field. In the forward direction from Dedekind ERH, the cyclic class
field of the input character supplies the zeta function and the primitive
factor. In the reverse direction, the conductor-one character gives
pointwise ERH directly, without an analytic hypothesis. The zeta transport
lemma then gives the Formal Conjectures formulation for fields in every
universe. The equivalence also yields the strip predicate for a ray
presentation at a larger modulus.

Issue #36 depends on the universal Dedekind theorem in #35 and the
continuation and strip holomorphy below. The checked implications provide
the application once those inputs are proved.

## Continuation needed for relative abelian factorization

The pinned `Hecke.ModulusOne` proves continuation for all ordinary ideal class
characters. The pinned `DirichletCharacter.Primitive.RayClass` and Mathlib's
Dirichlet continuation give continuation and strip holomorphy for every ray
character over ℚ.
`ERH.FiniteOrderHecke` checks both specializations. The pinned
`DedekindZeta.CompletedPartialZeta` constructs completed partial zeta functions
of ordinary ideal classes. The repository's
`Lib.ClassField.HeckeL.ContinuationAtOne` proves real analyticity near 1 for
the partial functions it studies.

For an arbitrary number field and primitive ray class character, the needed
assertion is `HasHeckeContinuation η` and `AnalyticAt ℂ (heckeLFunctionC η) s`
throughout `0 < s.re < 1`. Both assertions require an analytic argument
beyond the pinned change-of-modulus and normal-form results.

[`ERH.RayTheta`](../src/ERH/RayTheta.lean) now identifies the integrated
primitive theta summand with the ray ideal weight and its archimedean
gamma factors. The proof includes odd real places and nonzero lattice
points at which the finite coefficient vanishes. When an integral element
generates a product of ideals, the contribution splits into the two
ideal weights and the gamma factor. The unit covariance and torsion
identity give this contribution for a full unit orbit.

[`ERH.RayThetaCone`](../src/ERH/RayThetaCone.lean) justifies exchanging the
lattice sum with integration and unfolds the result into an ordinary
ideal class sum for `Re(s) > 1`. The pinned `Grossencharacter.MellinKernel`
identifies the same cone integral with a Mellin transform and explicit
scaling factors.

For continuation, apply the shifted harmonic Poisson identity in
`Theta.Harmonic` to each congruence-lattice coset. Positive harmonic
degree or the checked zero residue-character mean can remove the zero
Fourier mode. [`ERH.RayThetaDecay`](../src/ERH/RayThetaDecay.lean) proves a
uniform small-radius bound for the remaining dual terms with bounded
coefficients. [`ERH.RayThetaPoisson`](../src/ERH/RayThetaPoisson.lean) proves
the exact Poisson expansion over the finite coset set and identifies the zero
Fourier coefficient with the residue mean. After subtracting the normalized
zero mode, the weighted kernel on the section of the norm-one surface has
uniform bound `C u⁻¹ᐟ² exp(−c u⁻¹ᐟᵈ)`, where `d = [K : ℚ]` and
`u` is the archimedean norm. The next step is to integrate this bound and
the large-radius bound in the two parts of the split Mellin transform.
