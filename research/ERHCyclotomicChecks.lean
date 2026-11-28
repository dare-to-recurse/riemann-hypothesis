import ERH.Main

/-! Specializations for the rational cyclotomic fields in issue #6. Run
`lake env lean research/ERHCyclotomicChecks.lean` in the verification unit after building
`ERH.Main`. -/

example : ERH.ExtendedRiemannHypothesis (CyclotomicField 1 ℚ) :=
  ERH.extendedRiemannHypothesis_of_isCyclotomicExtension 1 (CyclotomicField 1 ℚ)
    (cyclotomic := CyclotomicField.isCyclotomicExtension 1 ℚ)

example : ERH.ExtendedRiemannHypothesis (CyclotomicField 2 ℚ) :=
  ERH.extendedRiemannHypothesis_of_isCyclotomicExtension 2 (CyclotomicField 2 ℚ)
    (cyclotomic := CyclotomicField.isCyclotomicExtension 2 ℚ)
