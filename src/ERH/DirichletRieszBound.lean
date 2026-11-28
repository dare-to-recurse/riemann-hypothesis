module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.ZeroSide
public import TauCeti.NumberTheory.LFunctions.Hecke.RieszRemainder
public import TauCeti.NumberTheory.LSeries.RiemannZeta.ExplicitFormula
import Main
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.NumberTheory.LFunctions.Continued.RiemannZeta
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Riesz
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis

/-! # First Riesz remainder bounds for primitive Dirichlet characters -/

public section

open Complex MeasureTheory Set
open TauCeti TauCeti.LFunctions

namespace ERH

/-- Mellin uniqueness identifies the prime and zero sides for conductor one. -/
theorem primitiveDirichletRieszRemainder_one_eq_zeroSide :
    EqOn (1 : PrimitiveDirichletCharacter).rieszRemainder riemannZetaRieszZeroSide (Ici 1) := by
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one
    (PrimitiveDirichletCharacter.continuous_rieszRemainder 1).continuousOn
    continuousOn_riemannZetaRieszZeroSide ?_ ?_ ?_
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      (1 : PrimitiveDirichletCharacter).integrableOn_rieszRemainder_mul_cpow
        (s := 2) (by norm_num)
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      integrableOn_riemannZetaRieszZeroSide_mul_cpow (s := 2) (by norm_num)
  · intro s hs
    have hs' : 1 < s.re := by rw [hs]; norm_num
    have hprime := (1 : PrimitiveDirichletCharacter).integral_rieszRemainder_mul_cpow hs'
    have hzeta : (1 : PrimitiveDirichletCharacter).character.LFunction = riemannZeta := by
      rw [PrimitiveDirichletCharacter.character_one]
      exact DirichletCharacter.LFunction_modOne_eq
    rw [hzeta] at hprime
    simpa only [smul_eq_mul, mul_comm] using
      hprime.trans (integral_riemannZetaRieszZeroSide_mul_cpow hs').symm

/-- Mellin uniqueness identifies the prime and zero sides for every nontrivial
primitive Dirichlet character. -/
theorem primitiveDirichletRieszRemainder_eq_zeroSide_of_ne_one
    (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    EqOn χ.rieszRemainder (χ.character.rieszZeroSide χ.isPrimitive) (Ici 1) := by
  have hne : χ.character ≠ 1 := (PrimitiveDirichletCharacter.character_eq_one_iff χ).not.mpr hχ
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one
    χ.continuous_rieszRemainder.continuousOn (χ.character.continuousOn_rieszZeroSide χ.isPrimitive)
    ?_ ?_ ?_
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      χ.integrableOn_rieszRemainder_mul_cpow (s := 2) (by norm_num)
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      (χ.character.integrableOn_rieszZeroSide_mul_cpow_and_setIntegral_eq_rieszRemainderMellin
        χ.isPrimitive hne (s := 2) (by norm_num)).1
  · intro s hs
    have hs' : 1 < s.re := by rw [hs]; norm_num
    simpa only [smul_eq_mul, mul_comm] using (χ.integral_rieszRemainder_mul_cpow hs').trans
      (χ.character.integrableOn_rieszZeroSide_mul_cpow_and_setIntegral_eq_rieszRemainderMellin
        χ.isPrimitive hne hs').2.symm

/-- The gamma-pole correction fits a square-root bound on the closed upper ray. -/
private theorem exists_norm_rieszGammaCorrection_le_half {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ y ≥ 1, ‖rieszGammaCorrection a d y‖ ≤ C * y ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_norm_rieszGammaCorrection_le ha hd
  have h₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 le_rfl)
  exact ⟨C, h₀, fun y hy ↦ (hC y hy).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) h₀)⟩

/-- The inherited Dirichlet GRH gives a square-root bound for the first Riesz remainder,
with a constant depending on the primitive character. This includes conductor one. -/
theorem exists_norm_primitiveDirichletRieszRemainder_le
    (χ : PrimitiveDirichletCharacter) :
    ∃ C ≥ 0, ∀ y ≥ 1, ‖χ.rieszRemainder y‖ ≤ C * y ^ (1 / 2 : ℝ) := by
  by_cases hχ : χ = 1
  · subst χ
    have hord : TauCeti.OrderLE riemannZetaData.entireCompletion 1 := by
      rw [riemannZetaData_entireCompletion]
      exact orderLE_zetaEntireCompletion
    have hM := riemannZetaData_hasMeromorphicContinuation
    obtain ⟨A, hA₀, hA⟩ := hM.exists_norm_rieszZeroSeries_le_of_zeroFreeRightOf hord (by norm_num)
    have hfree : ZeroFreeRightOf (1 / 2) riemannZetaData.continuedL := by
      rw [riemannZetaData_continuedL]
      exact riemannHypothesis_iff_zeroFreeRightOf.mp riemannHypothesis
    specialize hA _ hfree
    rw [riemannZetaData_entireCompletion] at hA
    obtain ⟨B, hB₀, hB⟩ := exists_norm_rieszGammaCorrection_le_half
      (a := 2) (d := 2) (by norm_num) (by norm_num)
    let C := ‖(Real.log (2 * Real.pi) : ℂ)‖
    refine ⟨A + B + C, by positivity, fun y hy ↦ ?_⟩
    rw [primitiveDirichletRieszRemainder_one_eq_zeroSide hy, riemannZetaRieszZeroSide_def]
    have hC : C ≤ C * y ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow hy (by norm_num))
    calc
      _ ≤ ‖rieszZeroSeries zetaEntireCompletion y‖ + ‖rieszGammaCorrection 2 2 y‖ + C :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add (add_le_add (hA y hy) (hB y hy)) hC
  · have hne : χ.character ≠ 1 := (PrimitiveDirichletCharacter.character_eq_one_iff χ).not.mpr hχ
    have hfree : ZeroFreeRightOf (1 / 2) χ.character.LFunction := by
      rw [zeroFreeRightOf_iff_of_analyticAt (fun _ _ ↦ χ.character.analyticAt_LFunction (.inr hne))]
      exact fun s hs ↦ LFunction_ne_zero_of_half_lt_re χ.level χ.character s hs (.inl hne)
    obtain ⟨A, hA₀, hA⟩ := χ.isPrimitive.exists_norm_rieszZeroSeries_le_of_zeroFreeRightOf
    obtain ⟨B, hB₀, hB⟩ := exists_norm_rieszGammaCorrection_le_half
      χ.character.gammaPoleOffset_pos (d := 2) (by norm_num)
    let c := logDerivFinitePart χ.character.LFunction 0
    let m : ℂ := (meromorphicOrderAt χ.character.LFunction 0).untop₀
    let C := ‖c‖ + 3 * ‖m‖
    refine ⟨A + B + C, by positivity, fun y hy ↦ ?_⟩
    rw [primitiveDirichletRieszRemainder_eq_zeroSide_of_ne_one χ hχ hy,
      χ.character.rieszZeroSide_def]
    have hpow : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy (by norm_num)
    have hlog : 1 + Real.log y ≤ 3 * y ^ (1 / 2 : ℝ) := by
      linarith [Real.log_le_rpow_div (zero_le_one.trans hy) (show (0 : ℝ) < 1 / 2 by norm_num)]
    have hC : ‖c + m * (1 + (Real.log y : ℂ))‖ ≤ C * y ^ (1 / 2 : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [Real.log_nonneg hy])]
      calc
        _ ≤ ‖c‖ * y ^ (1 / 2 : ℝ) + ‖m‖ * (3 * y ^ (1 / 2 : ℝ)) :=
          add_le_add (le_mul_of_one_le_right (norm_nonneg _) hpow)
            (mul_le_mul_of_nonneg_left hlog (norm_nonneg _))
        _ = _ := by dsimp [C]; ring
    calc
      _ ≤ ‖rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion y‖ +
          ‖rieszGammaCorrection χ.character.gammaPoleOffset 2 y‖ + ‖c + m * (1 + (Real.log y : ℂ))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add (hA _ hfree y hy) (hB y hy)) hC

open PrimitiveDirichletCharacter in
/-- On the rational base, the primitive ray and Dirichlet presentations give the
same first Riesz remainder, including the trivial character's main term. -/
theorem primitiveRayClassRieszRemainder_rat_eq_dirichlet
    (χ : PrimitiveRayClassCharacter ℚ) (y : ℝ) :
    χ.rieszRemainder y = (toPrimitiveRayClassCharacter.symm χ).rieszRemainder y := by
  obtain ⟨ψ, rfl⟩ := toPrimitiveRayClassCharacter.surjective χ
  rw [Equiv.symm_apply_apply]
  have hcoeff : (toPrimitiveRayClassCharacter ψ).rieszCoeff =
      fun n : ℕ ↦ ψ.character n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    funext n
    rw [PrimitiveRayClassCharacter.rieszCoeff_def,
      normCoeff_vonMangoldtTransform_toPrimitiveRayClassCharacter]
  by_cases hψ : ψ = 1
  · subst ψ
    have hcoeff₁ : (normCoeff ℚ IdealArithmeticFunction.vonMangoldt : ℕ → ℂ) =
        fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) := by
      simpa only [toPrimitiveRayClassCharacter_one, PrimitiveRayClassCharacter.rieszCoeff_one,
        character_one_apply, one_mul] using hcoeff
    rw [toPrimitiveRayClassCharacter_one, PrimitiveRayClassCharacter.rieszRemainder_one,
      PrimitiveDirichletCharacter.rieszRemainder_one, hcoeff₁, NumberField.eulerKroneckerConstant_rat]
    push_cast
    rfl
  · have hne : toPrimitiveRayClassCharacter ψ ≠ 1 := fun h ↦
      hψ (toPrimitiveRayClassCharacter.injective (h.trans toPrimitiveRayClassCharacter_one.symm))
    have hnp : ψ.character ≠ 1 := (character_eq_one_iff ψ).not.mpr hψ
    have heq : heckeLFunctionC (toPrimitiveRayClassCharacter ψ).character = ψ.character.LFunction :=
      funext fun _ ↦ ψ.heckeLFunctionC_toPrimitiveRayClassCharacter_apply (.inr hnp)
    rw [PrimitiveRayClassCharacter.rieszRemainder_of_ne_one _ hne,
      PrimitiveDirichletCharacter.rieszRemainder_of_ne_one hψ, hcoeff, heq]

/-- The square-root first Riesz remainder bound holds for all primitive ray class
characters of the rational field. -/
theorem exists_norm_primitiveRayClassRieszRemainder_rat_le (χ : PrimitiveRayClassCharacter ℚ) :
    ∃ C ≥ 0, ∀ y ≥ 1, ‖χ.rieszRemainder y‖ ≤ C * y ^ (1 / 2 : ℝ) := by
  simpa only [primitiveRayClassRieszRemainder_rat_eq_dirichlet] using
    exists_norm_primitiveDirichletRieszRemainder_le
      (PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter.symm χ)

end ERH
