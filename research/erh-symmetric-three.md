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

[`ERH.SymmetricThreeFactorization`](../src/ERH/SymmetricThreeFactorization.lean)
applies the relative abelian factorization to the cyclic cubic layer.
`ERH.dedekindZetaC_s3_eq_mul_cubicFactors` identifies the three factors in
the strip under `ERH.HasPrimitiveHeckeContinuation` over the quadratic
base. The two nontrivial factors are the primitive pullbacks of an
order-three character and its inverse.

[`ERH.SymmetricThreeConjugation`](../src/ERH/SymmetricThreeConjugation.lean)
transports primes, norms, arithmetic Frobenius and inertia along an odd
automorphism of the sextic field and its restriction to the quadratic base.
`ERH.heckeLFunctionC_s3_inv` uses the resulting equality of Euler products,
including factors at ramified primes. Under the same continuation assumption,
`ERH.dedekindZetaC_s3_eq_mul_cubicFactor_sq` gives the squared-factor identity
for the sextic zeta in the strip. The identity for the nonnormal cubic field
and the explicit bad-prime checks remain open.
