import ERH.Abelian
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-! Checks for issue #9. Run `lake env lean research/ERHAbelianChecks.lean`
after building `ERH.Abelian`. -/

open NumberField

example : ERH.ExtendedRiemannHypothesis ℚ := ERH.extendedRiemannHypothesis_of_isAbelianGalois ℚ

private abbrev Seventh := CyclotomicField 7 ℚ

local instance : IsCyclotomicExtension {7} ℚ Seventh :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

local instance : IsAbelianGalois ℚ Seventh := IsCyclotomicExtension.isAbelianGalois {7} ℚ Seventh

private noncomputable abbrev RealSeventh : IntermediateField ℚ Seventh :=
  (maximalRealSubfield Seventh).toIntermediateField (SubfieldClass.ratCast_mem _)

example : Module.finrank ℚ RealSeventh = 3 := by
  change Module.finrank ℚ (maximalRealSubfield Seventh) = 3
  simpa [Nat.totient_prime Nat.prime_seven] using
    TauCeti.IsCyclotomicExtension.Rat.finrank_rat_maximalRealSubfield
      (K := Seventh) 7 (by decide)

example : ERH.ExtendedRiemannHypothesis RealSeventh :=
  ERH.extendedRiemannHypothesis_of_isAbelianGalois RealSeventh
