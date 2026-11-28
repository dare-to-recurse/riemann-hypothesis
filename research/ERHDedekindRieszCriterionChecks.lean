import ERH.AbelianRieszBound
import ERH.DedekindRieszCriterion

/-! An application of the smoothed criterion with the checked abelian fieldwise bound. -/

open Filter TauCeti.LFunctions

example (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ERH.ExtendedRiemannHypothesis K := by
  obtain ⟨C, hC, hbound⟩ := ERH.exists_norm_dedekindRieszRemainder_le_of_isAbelianGalois K
  apply ERH.extendedRiemannHypothesis_of_eventually_dedekindRieszRemainder_re_le K
  intro ε hε
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  exact (Complex.re_le_norm _).trans ((hbound y hy).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
      (le_add_of_nonneg_right hε.le)) hC))
