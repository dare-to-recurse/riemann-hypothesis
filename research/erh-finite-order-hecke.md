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

The three reference statements in [`ERHHeckeChallenge.lean`](../ERHHeckeChallenge.lean)
import only the predicates and their dependencies. The milestone verifier uses
[`comparator-erh-hecke.json`](../comparator-erh-hecke.json).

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

## Continuation needed for relative abelian factorization

The pinned `Hecke.ModulusOne` proves continuation for all ordinary ideal class
characters. The pinned `DirichletCharacter.Primitive.RayClass` and Mathlib's
Dirichlet continuation give continuation for every ray character over ℚ.
`ERH.FiniteOrderHecke` checks both specializations. The pinned
`DedekindZeta.CompletedPartialZeta` constructs completed partial zeta functions
of ordinary ideal classes. The repository's
`Lib.ClassField.HeckeL.ContinuationAtOne` proves real analyticity near 1 for
the partial functions it studies.

For an arbitrary number field and primitive ray class character, the needed
assertion is `HasHeckeContinuation η` and `AnalyticAt ℂ (heckeLFunctionC η) s`
throughout `0 < s.re < 1`. Both assertions require an analytic argument
beyond the pinned change-of-modulus and normal-form results. The next step is
to extend the partial-zeta theta argument to ray conditions and real signs,
or import a compatible proof of continuation and strip holomorphy.

## Weighted primitive ray theta kernels

The harmonic factor accounts for the real signs in the ray weight.
`ERH.integral_unitCone_weightedHeckeTheta_sub_eq_rayClassSum` unfolds the
centered, weighted cone integral into a Dirichlet sum over one ordinary
ideal class on `Re(s) > 1`. Its prefactor includes the gamma factors, the
weight and norm of the integral representative, and the torsion order.
[Unfolding proof](../src/ERH/RayThetaCone.lean)

A representative prime to the finite modulus surjects onto its residue
ring. `ERH.weighted_heckeTheta_eq_residuePoisson` applies shifted harmonic
Poisson summation to each residue coset. The coefficient at zero is the
residue mean. After subtracting the zero mode, the weighted kernel has
uniform small-radius bound `C u⁻¹ᐟ² exp(−c u⁻¹ᐟᵈ)` on the norm-one
section, where `u` is the archimedean norm and `d = [K : ℚ]`.
[Poisson expansion and decay](../src/ERH/RayThetaPoisson.lean)

## Meromorphic continuation

The split Mellin transform integrates the rapidly decaying remainders on
each side of one and adds the two explicit terms removed at the endpoints.
The resulting function continues the weighted ray theta cone integral
and is analytic away from zero and one.
[Split Mellin](../src/ERH/SplitMellin.lean) ·
[Ray theta cone](../src/ERH/RayThetaMellin.lean)

For each ordinary ideal class, an integral representative of the inverse
class can be chosen prime to the modulus. Dividing its continued cone
integral by the nonzero norm, gamma, torsion, and ideal weight factors
recovers the class’s contribution on `Re(s) > 1`. Summing over the finite
class group gives the defining Dirichlet series there and identifies the
canonical continued function. The same argument proves strip holomorphy.
The imprimitive presentation follows by adding its finite Euler correction.
[Global continuation](../src/ERH/RayHeckeContinuation.lean)

## Relative abelian factorization

[`ERH.AbelianArtin`](../src/ERH/AbelianArtin.lean) identifies the conductor of
each Artin pullback with that of its kernel field. At each finite prime, a
character nontrivial on inertia has primitive weight zero. A character
trivial on inertia has the arithmetic Frobenius value of the unramified
kernel field at that prime.

[`ERH.AbelianFactorization`](../src/ERH/AbelianFactorization.lean) computes
the product of Euler factors by passing to the inertia quotient. It proves
the exact relative zeta product on `Re(s) > 1` with the base zeta as its
trivial factor. Meromorphic uniqueness gives the identity on the open
right half-plane away from one. The finite product transfers zeros in
both directions, including simultaneous zeros. The real cyclic cubic
subfield of ℚ(ζ₇) exercises the factorization and zero transfer.
[Lean check](ERHAbelianFactorizationChecks.lean)

## Universal equivalence

Over each base field, the faithful character of the cyclic class field
pulls back to the original finite-order idèle class character. Any strip
zero of its primitive L-function is a zero of the top field’s Dedekind
zeta by the relative product. In the reverse direction, the trivial ray
character of conductor one recovers the base field’s Dedekind ERH.

The pinned class field construction lives in universe zero. A rational
algebra isomorphism from a shrunk model transports the Dedekind statement
to any universe. Inflation to an imprimitive presentation includes the
finite Euler correction, which is nonvanishing in the strip. Issue #36
depends on the full Dedekind theorem in #35.
[Equivalence and corollaries](../src/ERH/HeckeEquivalence.lean)
