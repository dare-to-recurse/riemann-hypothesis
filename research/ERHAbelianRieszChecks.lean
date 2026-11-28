import ERH.AbelianRieszBound
import Mathlib.NumberTheory.Cyclotomic.Basic

/-! The first Dedekind Riesz bound includes the rational and a cyclotomic field. -/

open TauCeti.LFunctions

example : ∃ C ≥ 0, ∀ y ≥ 1,
    ‖(1 : PrimitiveRayClassCharacter ℚ).rieszRemainder y‖ ≤ C * y ^ (1 / 2 : ℝ) :=
  ERH.exists_norm_dedekindRieszRemainder_le_of_isAbelianGalois ℚ

example : ∃ C ≥ 0, ∀ y ≥ 1,
    ‖(1 : PrimitiveRayClassCharacter (CyclotomicField 5 ℚ)).rieszRemainder y‖ ≤
      C * y ^ (1 / 2 : ℝ) := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  have : IsAbelianGalois ℚ (CyclotomicField 5 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {5} ℚ (CyclotomicField 5 ℚ)
  exact ERH.exists_norm_dedekindRieszRemainder_le_of_isAbelianGalois (CyclotomicField 5 ℚ)
