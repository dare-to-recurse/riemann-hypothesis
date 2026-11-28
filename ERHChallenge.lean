import Challenge
import ERH.Statements

/-! Independent ERH statements, alongside the inherited
challenge declarations. This module is only a reference for Comparator. -/

theorem ERH.dedekindZetaZerosOnLine_rat :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC ℚ s = 0 →
      s.re = 1 / 2 := by
  sorry

theorem ERH.extendedRiemannHypothesis_rat :
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta ℚ Z →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2 := by
  sorry

theorem ERH.dedekindZetaZerosOnLine_of_isCyclotomicExtension (n : ℕ) [NeZero n] (K : Type*)
    [Field K] [NumberField K] [cyclotomic : IsCyclotomicExtension {n} ℚ K] :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 →
      s.re = 1 / 2 := by
  sorry

theorem ERH.extendedRiemannHypothesis_of_isCyclotomicExtension (n : ℕ) [NeZero n] (K : Type*)
    [Field K] [NumberField K] [cyclotomic : IsCyclotomicExtension {n} ℚ K] :
    ERH.ExtendedRiemannHypothesis K := by
  sorry

theorem ERH.dedekindZetaZerosOnLine_quadratic (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 →
      s.re = 1 / 2 := by
  sorry

theorem ERH.extendedRiemannHypothesis_quadratic (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) : ERH.ExtendedRiemannHypothesis K := by
  sorry

theorem ERH.dedekindZetaZerosOnLine_of_cyclotomic_subfield (n : ℕ) [NeZero n]
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
    (E : IntermediateField ℚ L) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC E s = 0 →
      s.re = 1 / 2 := by
  sorry

theorem ERH.extendedRiemannHypothesis_of_cyclotomic_subfield (n : ℕ) [NeZero n]
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
    (E : IntermediateField ℚ L) : ERH.ExtendedRiemannHypothesis E := by
  sorry

theorem ERH.dedekindZetaZerosOnLine_of_isAbelianGalois (K : Type*) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 →
      s.re = 1 / 2 := by
  sorry

theorem ERH.extendedRiemannHypothesis_of_isAbelianGalois (K : Type*) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : ERH.ExtendedRiemannHypothesis K := by
  sorry
