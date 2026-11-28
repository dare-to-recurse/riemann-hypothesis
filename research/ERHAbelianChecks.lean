import ERH.Main
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-! Checks for issue #9. Run `lake env lean research/ERHAbelianChecks.lean`
in the verification unit after building `ERH.Main`. -/

open NumberField

example : ERH.ExtendedRiemannHypothesis ℚ := ERH.extendedRiemannHypothesis_of_isAbelianGalois ℚ

private abbrev Seventh := CyclotomicField 7 ℚ

local instance : IsCyclotomicExtension {7} ℚ Seventh :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

local instance : IsAbelianGalois ℚ Seventh := IsCyclotomicExtension.isAbelianGalois {7} ℚ Seventh

private noncomputable abbrev RealSeventh : IntermediateField ℚ Seventh :=
  (maximalRealSubfield Seventh).toIntermediateField (SubfieldClass.ratCast_mem _)

private theorem realSeventh_finrank : Module.finrank ℚ RealSeventh = 3 := by
  change Module.finrank ℚ (maximalRealSubfield Seventh) = 3
  simpa [Nat.totient_prime Nat.prime_seven] using
    TauCeti.IsCyclotomicExtension.Rat.finrank_rat_maximalRealSubfield
      (K := Seventh) 7 (by decide)

example : RealSeventh ≠ ⊤ := by
  intro hTop
  have hDegree := realSeventh_finrank
  rw [hTop, IntermediateField.finrank_top', IsCyclotomicExtension.Rat.finrank 7 Seventh,
    Nat.totient_prime Nat.prime_seven] at hDegree
  nomatch hDegree

example : ERH.ExtendedRiemannHypothesis RealSeventh :=
  ERH.extendedRiemannHypothesis_of_isAbelianGalois RealSeventh
