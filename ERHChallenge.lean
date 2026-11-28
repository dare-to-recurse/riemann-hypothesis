import Challenge
import ERH.Statements

/-! Independent rational-field ERH statements, alongside the inherited
challenge declarations. This module is only a reference for Comparator. -/

theorem ERH.dedekindZetaZerosOnLine_rat :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC ℚ s = 0 →
      s.re = 1 / 2 := by
  sorry

theorem ERH.extendedRiemannHypothesis_rat :
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta ℚ Z →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2 := by
  sorry
