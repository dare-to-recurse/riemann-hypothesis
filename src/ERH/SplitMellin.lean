module

public import TauCeti.Analysis.MellinTransform.Basic
public import Mathlib.Analysis.Meromorphic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Mellin continuation by subtracting two endpoint terms -/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace ERH

/-- The Mellin integral split at one after removing the leading power at zero and the
constant at infinity, with those terms integrated explicitly. -/
def twoEndpointMellin (f : ℝ → ℂ) (a b κ : ℂ) (s : ℂ) : ℂ :=
  ((∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • (f t - (t : ℂ) ^ (-κ) • b)) +
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • (f t - a)) + b / (s - κ) - a / s

private theorem locallyIntegrableOn_sub_cpow (f : ℝ → ℂ) (b κ : ℂ)
    (hf : LocallyIntegrableOn f (Ioi 0)) :
    LocallyIntegrableOn (fun t ↦ f t - (t : ℂ) ^ (-κ) • b) (Ioi 0) :=
  hf.sub (TauCeti.locallyIntegrableOn_cpow_smul (locallyIntegrableOn_const b) (-κ))

/-- The sum of the two centered endpoint integrals is entire when the respective remainders
have every power bound. -/
theorem differentiable_twoEndpointMellin_integrals
    (f : ℝ → ℂ) (a b κ : ℂ) (hf : LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ r : ℝ, (fun t ↦ f t - (t : ℂ) ^ (-κ) • b) =O[𝓝[>] 0] (· ^ r))
    (hTop : ∀ r : ℝ, (fun t ↦ f t - a) =O[atTop] (· ^ r)) :
    Differentiable ℂ fun s : ℂ ↦
      (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • (f t - (t : ℂ) ^ (-κ) • b)) +
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • (f t - a) := by
  intro s
  exact (TauCeti.differentiableAt_integral_Ioc_cpow_smul_of_isBigO
      (locallyIntegrableOn_sub_cpow f b κ hf) (h0 (-(s.re - 1))) (sub_one_lt _)).add
    (TauCeti.differentiableAt_integral_Ioi_cpow_smul_of_isBigO
      (hf.sub (locallyIntegrableOn_const a)) (hTop (-(s.re + 1))) (lt_add_one _))

/-- The split Mellin formula extends meromorphically to the whole plane. -/
theorem meromorphic_twoEndpointMellin
    (f : ℝ → ℂ) (a b κ : ℂ) (hf : LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ r : ℝ, (fun t ↦ f t - (t : ℂ) ^ (-κ) • b) =O[𝓝[>] 0] (· ^ r))
    (hTop : ∀ r : ℝ, (fun t ↦ f t - a) =O[atTop] (· ^ r)) :
    Meromorphic (twoEndpointMellin f a b κ) := by
  intro s
  have hI := (differentiable_twoEndpointMellin_integrals f a b κ hf h0 hTop).analyticAt s
  have hκ : AnalyticAt ℂ (fun w : ℂ ↦ w - κ) s := analyticAt_id.sub analyticAt_const
  have hb : AnalyticAt ℂ (fun _ : ℂ ↦ b) s := analyticAt_const
  have ha : AnalyticAt ℂ (fun _ : ℂ ↦ a) s := analyticAt_const
  exact (hI.meromorphicAt.fun_add (hb.meromorphicAt.fun_div hκ.meromorphicAt)).fun_sub
    (ha.meromorphicAt.fun_div analyticAt_id.meromorphicAt)

theorem analyticAt_twoEndpointMellin
    (f : ℝ → ℂ) (a b κ : ℂ) (hf : LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ r : ℝ, (fun t ↦ f t - (t : ℂ) ^ (-κ) • b) =O[𝓝[>] 0] (· ^ r))
    (hTop : ∀ r : ℝ, (fun t ↦ f t - a) =O[atTop] (· ^ r))
    {s : ℂ} (hs : s ≠ 0) (hsκ : s ≠ κ) :
    AnalyticAt ℂ (twoEndpointMellin f a b κ) s := by
  have hI := (differentiable_twoEndpointMellin_integrals f a b κ hf h0 hTop).analyticAt s
  have hκ : AnalyticAt ℂ (fun w : ℂ ↦ w - κ) s := analyticAt_id.sub analyticAt_const
  have hb : AnalyticAt ℂ (fun _ : ℂ ↦ b) s := analyticAt_const
  have ha : AnalyticAt ℂ (fun _ : ℂ ↦ a) s := analyticAt_const
  exact (hI.add (hb.fun_div hκ (sub_ne_zero.mpr hsκ))).sub
    (ha.fun_div analyticAt_id hs)

/-- On its initial half-plane, the split Mellin formula is the ordinary Mellin transform
of the function centered by its constant term at infinity. -/
theorem hasMellin_twoEndpointMellin
    (f : ℝ → ℂ) (a b κ : ℂ) (hf : LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ r : ℝ, (fun t ↦ f t - (t : ℂ) ^ (-κ) • b) =O[𝓝[>] 0] (· ^ r))
    (hTop : ∀ r : ℝ, (fun t ↦ f t - a) =O[atTop] (· ^ r))
    {s : ℂ} (hs : 0 < s.re) (hsκ : 0 < (s - κ).re) :
    HasMellin (fun t ↦ f t - a) s (twoEndpointMellin f a b κ s) := by
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) • (f t - a)
  let P : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) • (f t - (t : ℂ) ^ (-κ) • b)
  let Q : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) • ((t : ℂ) ^ (-κ) • b)
  let A : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) • a
  have hP : IntegrableOn P (Ioc 0 1) :=
    TauCeti.integrableOn_Ioc_cpow_smul_of_isBigO
      (locallyIntegrableOn_sub_cpow f b κ hf) (h0 (-(s.re - 1))) (sub_one_lt _)
  have hQ : IntegrableOn Q (Ioc 0 1) :=
    TauCeti.integrableOn_Ioc_cpow_smul_cpow_smul (z := s) (w := -κ) (by simpa [sub_eq_add_neg] using hsκ) b
  have hA : IntegrableOn A (Ioc 0 1) := by
    simpa only [cpow_zero, one_smul] using
      TauCeti.integrableOn_Ioc_cpow_smul_cpow_smul (z := s) (w := 0) (by simpa using hs) a
  have htop : IntegrableOn F (Ioi 1) :=
    TauCeti.integrableOn_Ioi_cpow_smul_of_isBigO (hf.sub (locallyIntegrableOn_const a))
      (hTop (-(s.re + 1))) (lt_add_one _)
  have hsplit : F = P + Q - A := funext fun t ↦ by
    simp only [F, P, Q, A, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hbottom : IntegrableOn F (Ioc 0 1) := hsplit ▸ ((hP.add hQ).sub hA)
  have hQval : ∫ t in Ioc (0 : ℝ) 1, Q t = b / (s - κ) := by
    simpa only [Q, smul_eq_mul, div_eq_mul_inv, sub_eq_add_neg, mul_comm] using
      TauCeti.integral_Ioc_cpow_smul_cpow_smul (z := s) (w := -κ) (by simpa [sub_eq_add_neg] using hsκ) b
  have hAval : ∫ t in Ioc (0 : ℝ) 1, A t = a / s := by
    simpa only [A, cpow_zero, one_smul, smul_eq_mul, div_eq_mul_inv, add_zero, one_mul, mul_one, mul_comm] using
      TauCeti.integral_Ioc_cpow_smul_cpow_smul (z := s) (w := 0) (by simpa using hs) a
  constructor
  · rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hbottom.union htop
  · change (∫ t in Ioi (0 : ℝ), F t) = _
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hbottom htop]
    have heq : ∫ t in Ioc (0 : ℝ) 1, F t =
        (∫ t in Ioc (0 : ℝ) 1, P t) + (∫ t in Ioc (0 : ℝ) 1, Q t) -
          (∫ t in Ioc (0 : ℝ) 1, A t) := by
      rw [hsplit]
      exact (integral_sub (hP.add hQ) hA).trans
        (congrArg (fun z ↦ z - ∫ t in Ioc (0 : ℝ) 1, A t) (integral_add hP hQ))
    rw [heq, hQval, hAval, twoEndpointMellin]
    abel

/-- At zero, an inverse stretched exponential still dominates every power after
multiplication by any fixed real power. -/
theorem isBigO_rpow_of_isBigO_inv_exp {f : ℝ → ℂ} {c α β : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hf : f =O[𝓝[>] 0] (fun t ↦ t ^ β * Real.exp (-c * t ^ (-α)))) (r : ℝ) :
    f =O[𝓝[>] 0] (· ^ r) := by
  have h := ((TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα (β - r)).comp_tendsto
    tendsto_inv_nhdsGT_zero).isBigO
  have h' : (fun t : ℝ ↦ Real.exp (-c * t ^ (-α))) =O[𝓝[>] 0] (· ^ (r - β)) :=
    h.congr' (Eventually.of_forall fun t ↦ by simp [Real.rpow_neg_eq_inv_rpow])
      (Eventually.of_forall fun t ↦ by rw [Function.comp_apply, ← Real.rpow_neg_eq_inv_rpow, neg_sub])
  refine hf.trans ((isBigO_refl (fun t : ℝ ↦ t ^ β) _).mul h' |>.congr' .rfl ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← Real.rpow_add (show 0 < t from ht)]
  congr 1
  ring

end ERH
