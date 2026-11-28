module

public import ERH.DedekindRieszTransform
public import ERH.Specification
public import Lib.Analytic.Landau
import ERH.DedekindZeta
import TauCeti.Analysis.LaplaceTransform.Mellin
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz

/-! # A one-sided zero criterion for the first Dedekind Riesz remainder -/

public noncomputable section

open Complex Filter MeasureTheory Set
open TauCeti TauCeti.LFunctions
open scoped Topology

namespace ERH

variable (K : Type*) [Field K] [NumberField K]

private abbrev riesz (x : ℝ) := (1 : PrimitiveRayClassCharacter K).rieszRemainder x

private theorem ofReal_re_riesz (x : ℝ) : ((riesz K x).re : ℂ) = riesz K x := by
  simp only [riesz, PrimitiveRayClassCharacter.rieszRemainder_one,
    rieszSum_normCoeff_vonMangoldt_eq K, ← ofReal_add, ofReal_re]

/-- The normalized first Dedekind Riesz remainder satisfies the transform and residue
hypotheses of the one-sided Landau lemma from the inherited GRH proof. -/
theorem isPolar_dedekindRieszRemainder :
    New.IsPolar
      (fun v ↦ ((1 : PrimitiveRayClassCharacter K).rieszRemainder (Real.exp v)).re * Real.exp (-v))
      (fun ρ ↦ ((meromorphicOrderAt (dedekindZetaC K) ρ).untop₀ : ℂ) / (ρ * (1 - ρ))) := by
  let R := riesz K
  let Φ := rieszRemainderMellin (dedekindZetaC K)
  have hcont : Continuous R := PrimitiveRayClassCharacter.continuous_rieszRemainder _
  obtain ⟨C, hC₀, hC⟩ := exists_norm_rieszSum_normCoeff_vonMangoldt_sub_mul_log_add_le K
  refine ⟨((continuous_re.comp (hcont.comp Real.continuous_exp)).mul
    (Real.continuous_exp.comp continuous_neg)).measurable,
    C, Φ, meromorphicOn_univ.mp (meromorphicNFOn_rieszRemainderMellin _).meromorphicOn,
    ?_, ?_, ?_⟩
  · intro v hv
    have h₁ : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv
    have hR : ‖R (Real.exp v)‖ ≤ C * Real.exp v := by
      simpa only [R, riesz, PrimitiveRayClassCharacter.rieszRemainder_one,
        ofReal_sub, ofReal_mul, ofReal_add, ofReal_one,
        sub_add_eq_add_sub, ← add_sub_assoc, mul_comm] using
        hC (Real.exp v) h₁
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ‖R (Real.exp v)‖ * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right (abs_re_le_norm _) (Real.exp_pos _).le
      _ ≤ (C * Real.exp v) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := le_mul_of_one_le_right hC₀ h₁
  · intro s hs
    have hs' : 1 < s.re := by linarith
    have h := (hasLaplace_comp_exp_iff R s (Φ s) 0).mpr (by
      simpa only [Real.exp_zero, neg_add', smul_eq_mul, mul_comm] using
        And.intro ((1 : PrimitiveRayClassCharacter K).integrableOn_rieszRemainder_mul_cpow hs')
          (integral_dedekindRieszRemainder_mul_cpow K hs'))
    refine h.integral_eq.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_)
    change Complex.exp (-s * v) * R (Real.exp v) =
      (((R (Real.exp v)).re * Real.exp (-v) : ℝ) : ℂ) * Complex.exp ((1 - s) * v)
    rw [ofReal_mul, ofReal_re_riesz K, ofReal_exp, ofReal_neg, mul_assoc, ← Complex.exp_add,
      mul_comm (Complex.exp (-s * v))]
    congr 2
    ring
  · intro ρ hρ
    have hM := meromorphic_dedekindZetaC K
    by_cases h₁ : ρ = 1
    · subst ρ
      simpa using New.tendsto_sub_mul_of_continuousAt
        hM.analyticAt_rieszRemainderMellin_one.continuousAt
    · obtain ⟨G, hG, hval, heq⟩ := hM.exists_analyticAt_mul_rieszRemainderMellin
        (ne_zero_of_re_pos hρ) h₁
      dsimp only
      rw [← hval]
      exact (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

private theorem re_dedekindRiesz_residue_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ (((meromorphicOrderAt (dedekindZetaC K) (x : ℂ)).untop₀ : ℂ) /
      ((x : ℂ) * (1 - (x : ℂ)))).re := by
  rcases lt_trichotomy x 1 with hlt | heq | hgt
  · have hne : (x : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
    have horder := (analyticAt_dedekindZetaC K hne).meromorphicOrderAt_nonneg
    have hfin := meromorphicOrderAt_dedekindZetaC_ne_top K (x : ℂ)
    have hn : 0 ≤ (meromorphicOrderAt (dedekindZetaC K) (x : ℂ)).untop₀ := by
      rw [← WithTop.coe_le_coe, WithTop.coe_untop₀_of_ne_top hfin]
      exact horder
    rw [← ofReal_intCast, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_div, ofReal_re]
    exact div_nonneg (by exact_mod_cast hn) (mul_nonneg hx.le (sub_nonneg.mpr hlt.le))
  · subst x
    simp
  · have hre : 1 < (x : ℂ).re := by simpa using hgt
    have hZ : dedekindZetaC K (x : ℂ) ≠ 0 := by
      rw [dedekindZetaC_eq_dedekindZeta K hre]
      exact dedekindZeta_ne_zero_of_one_lt_re hre
    have horder := (meromorphicNFOn_dedekindZetaC K (mem_univ (x : ℂ)))
    rw [horder.meromorphicOrderAt_eq_zero_iff.mpr hZ]
    simp

/-- If the first Dedekind Riesz remainder is eventually at most a constant times
`y ^ β`, there are no critical-strip zeros to the right of `β`. -/
theorem dedekindZetaC_ne_zero_of_eventually_dedekindRieszRemainder_re_le_rpow
    {β C : ℝ} (hβ : 0 < β)
    (hbound : ∀ᶠ y in atTop, ((1 : PrimitiveRayClassCharacter K).rieszRemainder y).re ≤ C * y ^ β)
    {ρ : ℂ} (hρ₀ : β < ρ.re) (hρ₁ : ρ.re < 1) : dedekindZetaC K ρ ≠ 0 := by
  have hv : ∀ᶠ v : ℝ in atTop, (riesz K (Real.exp v)).re * Real.exp (-v) ≤
      C * Real.exp ((β - 1) * v) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually hbound] with v hv
    refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_mul, ← Real.exp_add]
    ring_nf
  have hr := (isPolar_dedekindRieszRemainder K).landau hβ
    (fun x hx ↦ re_dedekindRiesz_residue_nonneg K (hβ.trans hx)) hv hρ₀
  have h₀ : ρ ≠ 0 := ne_zero_of_re_pos (hβ.trans hρ₀)
  have h₁ : ρ ≠ 1 := by rintro rfl; simp at hρ₁
  have hn := (div_eq_zero_iff.mp hr).resolve_right (mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm))
  have hfin := meromorphicOrderAt_dedekindZetaC_ne_top K ρ
  have ho : meromorphicOrderAt (dedekindZetaC K) ρ = 0 := by
    rw [← WithTop.coe_untop₀_of_ne_top hfin, Int.cast_eq_zero.mp hn]
    rfl
  exact (analyticAt_dedekindZetaC K h₁).meromorphicOrderAt_nonpos_iff.mp ho.le

/-- Eventual upper bounds for the first Dedekind Riesz remainder at every exponent
`1 / 2 + ε`, with field- and exponent-dependent constants, imply ERH. -/
theorem extendedRiemannHypothesis_of_eventually_dedekindRieszRemainder_re_le
    (h : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ y in atTop,
      ((1 : PrimitiveRayClassCharacter K).rieszRemainder y).re ≤ C * y ^ (1 / 2 + ε)) :
    ExtendedRiemannHypothesis K := by
  apply (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr
  apply dedekindZetaZerosOnLine_of_rightStrip_ne_zero
  intro ρ h₀ h₁
  obtain ⟨β, hβ, hβρ⟩ := exists_between h₀
  obtain ⟨C, hC⟩ := h (β - 1 / 2) (sub_pos.mpr hβ)
  rw [show 1 / 2 + (β - 1 / 2) = β by ring] at hC
  exact dedekindZetaC_ne_zero_of_eventually_dedekindRieszRemainder_re_le_rpow K
    (by linarith) hC hβρ h₁

end ERH
