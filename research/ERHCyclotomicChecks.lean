import ERH.Cyclotomic

/-! Specializations for the rational cyclotomic fields in issue #6. Run
`lake env lean research/ERHCyclotomicChecks.lean` after building `ERH.Cyclotomic`. -/

example : ERH.DedekindZetaZerosOnLine (CyclotomicField 1 ℚ) :=
  ERH.dedekindZetaZerosOnLine_of_isCyclotomicExtension 1 (CyclotomicField 1 ℚ)
    (cyclotomic := CyclotomicField.isCyclotomicExtension 1 ℚ)

example : ERH.DedekindZetaZerosOnLine (CyclotomicField 2 ℚ) :=
  ERH.dedekindZetaZerosOnLine_of_isCyclotomicExtension 2 (CyclotomicField 2 ℚ)
    (cyclotomic := CyclotomicField.isCyclotomicExtension 2 ℚ)
