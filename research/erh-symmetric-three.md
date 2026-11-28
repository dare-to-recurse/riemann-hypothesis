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
