module

public import ERH.Specification
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.ErrorTransform
import ERH.DedekindZeta
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-! # Dedekind ERH from a prime ideal estimate -/

public section

open Asymptotics Complex Filter MeasureTheory Set
open TauCeti TauCeti.LFunctions
open scoped Asymptotics Topology

namespace ERH

variable (K : Type*) [Field K] [NumberField K]

/-- A bound on the prime-ideal Chebyshev error continues the pole-subtracted
logarithmic derivative holomorphically to the right of the bound's exponent. -/
theorem analyticAt_primePsiErrorTransform_of_isBigO {β : ℝ}
    (hbound : (fun x : ℝ ↦ primePsi K univ x - x) =O[atTop] fun x : ℝ ↦ x ^ β)
    {s : ℂ} (hs : β < s.re) : AnalyticAt ℂ (primePsiErrorTransform K) s := by
  let g : ℝ → ℂ := fun x ↦ ((primePsi K univ x - x : ℝ) : ℂ)
  let M : ℂ → ℂ := fun z ↦ ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-z - 1) • g x
  let U : Set ℂ := {z | β < z.re}
  have hgReal : LocallyIntegrable (primePsi K univ - id) :=
    (primePsi_mono (K := K) univ).locallyIntegrable.sub continuous_id.locallyIntegrable
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (hgReal.locallyIntegrableOn (Ioi 0))
  have hg : g =O[atTop] (· ^ (-(-β))) := by
    apply isBigO_norm_left.mp
    simpa only [g, norm_real, neg_neg] using hbound.norm_left
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hM : AnalyticOnNhd ℂ M U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    change β < z.re at hz
    have hz' : (-z).re < -β := by simpa only [neg_re, neg_lt_neg_iff] using hz
    exact ((differentiableAt_integral_Ioi_cpow_smul_of_isBigO hloc hg hz').comp z
      differentiableAt_id.neg).differentiableWithinAt
  have hEq (z : ℂ) (hz : 1 < z.re) : M z = primePsiErrorTransform K z := by
    have hsub (u : ℝ) :
        Real.exp u • ((Real.exp u : ℂ) ^ (-z - 1) • g (Real.exp u)) =
          Complex.exp (-z * u) • g (Real.exp u) := by
      rw [← smul_assoc, Complex.real_smul, ofReal_exp_cpow, ofReal_exp, ← Complex.exp_add]
      congr 2
      ring
    change (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-z - 1) • g x) = _
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    simpa only [hsub, g] using (hasLaplace_primePsi_sub_exp K hz).integral_eq
  let z₀ : ℂ := ((max β 1 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by
    change β < z₀.re
    dsimp only [z₀, ofReal_re]
    exact (le_max_left β 1).trans_lt (lt_add_one _)
  have hz₁ : 1 < z₀.re := by
    dsimp only [z₀, ofReal_re]
    exact (le_max_right β 1).trans_lt (lt_add_one _)
  have hev : M =ᶠ[𝓝 z₀] primePsiErrorTransform K := by
    filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds hz₁] with z hz
    exact hEq z hz
  have hF := meromorphicNFOn_primePsiErrorTransform K
  have hgerm := hM.meromorphicOn.eventuallyEq_of_isPreconnected
    (hF.meromorphicOn.mono_set (subset_univ U)) (convex_halfSpace_re_gt β).isPreconnected
    hz₀ hs (hev.filter_mono nhdsWithin_le_nhds)
  exact (hF (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (meromorphicOrderAt_congr hgerm ▸ (hM s hs).meromorphicOrderAt_nonneg)

/-- For a fixed field, a power bound on the full prime-ideal Chebyshev error
excludes zeros to the right of its exponent. The pole at one has order `-1`. -/
theorem zeroFreeRightOf_dedekindZetaC_of_primePsi_sub_isBigO {β : ℝ} (hβ : 0 ≤ β)
    (hbound : (fun x : ℝ ↦ primePsi K univ x - x) =O[atTop] fun x : ℝ ↦ x ^ β) :
    ZeroFreeRightOf β (dedekindZetaC K) := by
  rw [zeroFreeRightOf_dedekindZetaC_iff_forall_meromorphicOrderAt_primePsiErrorTransform_nonneg K hβ]
  exact fun _ hs ↦ (analyticAt_primePsiErrorTransform_of_isBigO K hbound hs).meromorphicOrderAt_nonneg

/-- The prime-ideal estimate `ψ_K(x) = x + O_{K,ε}(x^(1/2+ε))` for every positive
`ε` implies ERH for `K`. The bound is pointwise in the field. -/
theorem extendedRiemannHypothesis_of_primePsi_sub_isBigO
    (hbound : ∀ ε > (0 : ℝ),
      (fun x : ℝ ↦ primePsi K univ x - x) =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε)) :
    ExtendedRiemannHypothesis K := by
  apply (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr
  apply dedekindZetaZerosOnLine_of_rightStrip_ne_zero
  intro s hs h₁
  obtain ⟨β, hβ, hβs⟩ := exists_between hs
  have h := hbound (β - 1 / 2) (sub_pos.mpr hβ)
  rw [show 1 / 2 + (β - 1 / 2) = β by ring] at h
  have hz := zeroFreeRightOf_iff.mp (zeroFreeRightOf_dedekindZetaC_of_primePsi_sub_isBigO K
    (by linarith) h) s hβs
  have hsne : s ≠ 1 := by rintro rfl; simp at h₁
  exact (analyticAt_dedekindZetaC K hsne).meromorphicOrderAt_nonpos_iff.mp hz

end ERH
