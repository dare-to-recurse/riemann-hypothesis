module

public import ERH.RayThetaPoisson
public import ERH.SplitMellin
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay

/-! # Meromorphic continuation of the primitive ray theta cone integral -/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace ERH

section RayTheta

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField nonZeroDivisors Real

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The harmonic degree expressed in the radial coordinate with `archNorm (surfaceScale x t) = t`. -/
def thetaRadialDegree (χ : Grossencharacter K 𝔪) : ℝ :=
  (χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ))

open scoped Classical in
/-- The constant prefactor of Tau Ceti's normalized surface-average kernel. -/
def thetaSurfaceFactor (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℂ :=
  (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
    ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
      (χ.harmonicExponent w : ℝ)) / 2) : ℝ) *
    ((χ.heckeScale J) ^ (-thetaRadialDegree χ) : ℝ)

/-- The pinned Hecke Mellin kernel in the unscaled radial variable and with the full
archimedean weight. -/
def weightedSurfaceKernel (χ : Grossencharacter K 𝔪) (D : Set (realSpace K))
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) : ℂ :=
  (u ^ thetaRadialDegree χ : ℝ) * χ.heckeMellinKernel D J (u * χ.heckeScale J)

private theorem archWeight_surfaceScale (χ : Grossencharacter K 𝔪)
    (x : normOneSurface K) {u : ℝ} (hu : 0 ≤ u) :
    χ.archWeight (surfaceScale (x : realSpace K) u) =
      χ.archWeight (x : realSpace K) * u ^ thetaRadialDegree χ := by
  have hx w := ((mem_normOneSurface.mp x.property).1 w).le
  simp only [Grossencharacter.archWeight_def, surfaceScale_apply,
    Real.mul_rpow (hx _) (Real.rpow_nonneg hu _), Finset.prod_mul_distrib, ← Real.rpow_mul hu,
    thetaRadialDegree]
  congr 1
  have hexponent (w : InfinitePlace K) :
      (1 / (Module.finrank ℚ K : ℝ)) * ((χ.harmonicExponent w : ℝ) / 2) =
        (χ.harmonicExponent w : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) := by ring
  rw [← Real.rpow_sum_of_nonneg hu (fun _ _ ↦ by positivity), Grossencharacter.harmonicDegree_def,
    Nat.cast_sum, Finset.sum_congr rfl (fun w _ ↦ hexponent w), Finset.sum_div]

/-- The rescaled kernel is the full weighted surface average. -/
theorem weightedSurfaceKernel_eq_integral (χ : Grossencharacter K 𝔪)
    (D : Set (realSpace K)) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {u : ℝ} (hu : 0 ≤ u) :
    weightedSurfaceKernel χ D J u =
      thetaSurfaceFactor χ J * ∫ x in Subtype.val ⁻¹' D,
        (χ.archWeight (surfaceScale (x : realSpace K) u) : ℂ) *
          χ.heckeTheta J (surfaceScale (x : realSpace K) u) ∂surfaceHaar K := by
  have hscale := (χ.heckeScale_pos J).ne'
  rw [weightedSurfaceKernel, χ.heckeMellinKernel_def, mul_div_cancel_right₀ _ hscale]
  have hInt : (∫ x in Subtype.val ⁻¹' D,
      (χ.archWeight (surfaceScale (x : realSpace K) u) : ℂ) *
        χ.heckeTheta J (surfaceScale (x : realSpace K) u) ∂surfaceHaar K) =
      (u ^ thetaRadialDegree χ : ℝ) * ∫ x in Subtype.val ⁻¹' D,
        (χ.archWeight (x : realSpace K) : ℂ) * χ.heckeTheta J (surfaceScale (x : realSpace K) u)
          ∂surfaceHaar K := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [archWeight_surfaceScale χ x hu, ofReal_mul]
    ring
  rw [hInt]
  unfold thetaSurfaceFactor thetaRadialDegree
  rw [neg_div]
  ring_nf

theorem continuousOn_weightedSurfaceKernel (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    ContinuousOn (weightedSurfaceKernel χ D J) (Ioi 0) := by
  have hpow : ContinuousOn (fun u : ℝ ↦ ((u ^ thetaRadialDegree χ : ℝ) : ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht))
  have hscale : Continuous (fun u : ℝ ↦ u * χ.heckeScale J) := continuous_id.mul continuous_const
  have hk : ContinuousOn (fun u : ℝ ↦ χ.heckeMellinKernel D J (u * χ.heckeScale J)) (Ioi 0) :=
    (χ.continuousOn_heckeMellinKernel J hD.measurableSet hD.isBounded).comp hscale.continuousOn
      (fun t ht ↦ mul_pos ht (χ.heckeScale_pos J))
  exact hpow.mul hk

theorem weightedSurfaceKernel_const_mul (χ : Grossencharacter K 𝔪) (u : ℝ) :
    ((u ^ thetaRadialDegree χ : ℝ) : ℂ) * (χ.heckeEpsilon * mellinConstant K) =
      χ.heckeEpsilon * mellinConstant K := by
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with h | h
  · rw [h, zero_mul, mul_zero]
  · have hdeg := (χ.heckeEpsilon_eq_one_iff.mp h).2
    simp [hdeg, thetaRadialDegree]

theorem weightedSurfaceKernel_sub_const (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (D : Set (realSpace K)) (u : ℝ) :
    weightedSurfaceKernel χ D J u - χ.heckeEpsilon * mellinConstant K =
      ((u ^ thetaRadialDegree χ : ℝ) : ℂ) *
        (χ.heckeMellinKernel D J (u * χ.heckeScale J) - χ.heckeEpsilon * mellinConstant K) := by
  rw [weightedSurfaceKernel, mul_sub, weightedSurfaceKernel_const_mul]

/-- Multiplying by the harmless radial power and rescaling preserve every power bound at
infinity for the centered kernel. -/
theorem isBigO_weightedSurfaceKernel_sub_const_atTop (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (r : ℝ) :
    (fun t ↦ weightedSurfaceKernel χ D J t - χ.heckeEpsilon * mellinConstant K) =O[atTop]
      (· ^ r) := by
  let q := thetaRadialDegree χ
  let σ := χ.heckeScale J
  have hσ : 0 < σ := χ.heckeScale_pos J
  have h :=
    (χ.isBigO_heckeMellinKernel_sub_rpow J hD (r - q)).comp_tendsto (tendsto_id.atTop_mul_const hσ)
  have h' : (fun t ↦ χ.heckeMellinKernel D J (t * σ) - χ.heckeEpsilon * mellinConstant K) =O[atTop]
      (fun t ↦ t ^ (r - q)) := by
    refine (h.congr' .rfl ?_).trans (isBigO_const_mul_self (σ ^ (r - q)) (fun t : ℝ ↦ t ^ (r - q)) atTop)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change (t * σ) ^ (r - q) = σ ^ (r - q) * t ^ (r - q)
    rw [Real.mul_rpow ht hσ.le, mul_comm]
  have hp : (fun t : ℝ ↦ ((t ^ q : ℝ) : ℂ)) =O[atTop] (· ^ q) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simp only [Complex.norm_real, one_mul, le_rfl])
  refine (hp.mul h').congr' (Eventually.of_forall
    fun t ↦ (weightedSurfaceKernel_sub_const χ J D t).symm) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← Real.rpow_add ht, add_sub_cancel]

private theorem continuous_weightedTheta_on_surface (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {u : ℝ} (hu : 0 < u) :
    Continuous fun x : normOneSurface K ↦
      (χ.archWeight (surfaceScale (x : realSpace K) u) : ℂ) *
        χ.heckeTheta J (surfaceScale (x : realSpace K) u) := by
  have hweight : Continuous fun y : realSpace K ↦ (χ.archWeight y : ℂ) := by
    simp only [Grossencharacter.archWeight_def]
    exact continuous_ofReal.comp
      (continuous_finsetProd _ fun w _ ↦ (continuous_apply w).rpow_const fun _ ↦ Or.inr (by positivity))
  have hscale : Continuous fun x : normOneSurface K ↦ surfaceScale (x : realSpace K) u :=
    continuous_surfaceScale.comp (continuous_subtypeVal.prodMk continuous_const)
  refine (hweight.comp hscale).mul (continuous_iff_continuousAt.mpr fun x ↦ ?_)
  exact ContinuousAt.comp (g := χ.heckeTheta J)
    (χ.continuousAt_heckeTheta J (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu))
    hscale.continuousAt

open scoped Classical in
/-- The normalized zero Fourier coefficient of the weighted surface average. -/
def weightedSurfaceKernelZeroMode (χ : Grossencharacter K 𝔪)
    [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (A : (Ideal (𝓞 K))⁰)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (D : Set (realSpace K)) : ℂ :=
  let J := FractionalIdeal.mk0 K A
  let L := congruenceLattice 𝔪 J
  thetaSurfaceFactor χ J * ((surfaceHaar K).real (Subtype.val ⁻¹' D) : ℂ) *
    ((ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
      (residueThetaDualCoefficient 𝔪 A r χ.residueCharacter 0 * χ.harmonicFactor 0))

open scoped Classical in
/-- At zero the weighted surface kernel differs from its single Fourier mode by a
function smaller than every power. -/
theorem isBigO_weightedSurfaceKernel_sub_zeroMode_atZero
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) (p : ℝ) :
    (fun t ↦ weightedSurfaceKernel χ D (FractionalIdeal.mk0 K A) t -
      (t : ℂ) ^ (-(1 / 2 : ℂ)) • weightedSurfaceKernelZeroMode χ A r D) =O[𝓝[>] 0] (· ^ p) := by
  let J := FractionalIdeal.mk0 K A
  let S : Set (normOneSurface K) := Subtype.val ⁻¹' D
  let μ := surfaceHaar K
  let N := thetaSurfaceFactor χ J
  let L := congruenceLattice 𝔪 J
  let Z : ℂ := (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
    (residueThetaDualCoefficient 𝔪 A r χ.residueCharacter 0 * χ.harmonicFactor 0)
  let α : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hα : 0 < α := inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have hfinite : μ S < ⊤ := surfaceHaar_preimage_lt_top hD.isBounded
  have hS : MeasurableSet S := measurable_subtypeVal hD.measurableSet
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨c, hc, C, hC, hdecay⟩ :=
    exists_norm_weighted_heckeTheta_sub_zeroMode_surfaceScale_le χ hcond A hAM r hr hD
  apply isBigO_rpow_of_isBigO_inv_exp (β := -(1 / 2 : ℝ)) hc hα _ p
  refine IsBigO.of_bound (‖N‖ * (μ.real S) * C) ?_
  filter_upwards [hdecay, self_mem_nhdsWithin] with u hu hu0
  have hup : 0 < u := hu0
  let F (x : normOneSurface K) : ℂ := (χ.archWeight (surfaceScale (x : realSpace K) u) : ℂ) *
    χ.heckeTheta J (surfaceScale (x : realSpace K) u)
  let B : ℂ := (((√u)⁻¹ : ℝ) : ℂ) * Z
  let M : ℝ := C * (√u)⁻¹ * Real.exp (-c * u ^ (-α))
  have hbound (x : normOneSurface K) (hx : x ∈ S) : ‖F x - B‖ ≤ M := hu x hx
  have hi : IntegrableOn (fun x ↦ F x - B) S μ := by
    refine (integrable_const M).mono' ((continuous_weightedTheta_on_surface χ J hup).sub
      continuous_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    exact hbound x hx
  have hB : IntegrableOn (fun _ : normOneSurface K ↦ B) S μ := integrableOn_const hfinite.ne
  have hF : IntegrableOn F S μ := by
    refine (hi.add hB).congr (Eventually.of_forall fun x ↦ ?_)
    exact sub_add_cancel (F x) B
  have hpow : ((u : ℂ) ^ (-(1 / 2 : ℂ))) = (((√u)⁻¹ : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hup.le, Complex.ofReal_cpow hup.le, ofReal_neg, ofReal_div,
      ofReal_one, ofReal_ofNat]
  have hEq : weightedSurfaceKernel χ D J u -
      (u : ℂ) ^ (-(1 / 2 : ℂ)) • weightedSurfaceKernelZeroMode χ A r D =
      N * ∫ x in S, (F x - B) ∂μ := by
    have hR := weightedSurfaceKernel_eq_integral χ D J hup.le
    change weightedSurfaceKernel χ D J u = N * ∫ x in S, F x ∂μ at hR
    rw [hR, hpow, integral_sub hF hB, setIntegral_const, Complex.real_smul, smul_eq_mul]
    change N * (∫ x in S, F x ∂μ) - (((√u)⁻¹ : ℝ) : ℂ) * (N * (μ.real S : ℂ) * Z) =
      N * ((∫ x in S, F x ∂μ) - (μ.real S : ℂ) * B)
    unfold B
    ring
  rw [hEq, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖N‖ * (M * μ.real S) :=
      mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hfinite hbound) (norm_nonneg _)
    _ = _ := by dsimp only [M]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hup.le]; ring

open scoped Classical in
theorem thetaSurfaceFactor_ne_zero (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    thetaSurfaceFactor χ J ≠ 0 := by
  unfold thetaSurfaceFactor
  refine mul_ne_zero (mul_ne_zero
    (div_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)))
    (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')) ?_
  exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (χ.heckeScale_pos J) _).ne'

open scoped Classical in
/-- The shifted Mellin transform of Tau Ceti's normalized kernel becomes the unshifted
Mellin transform in the unscaled radial variable. -/
theorem hasMellin_weightedSurfaceKernel_sub_const
    (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ weightedSurfaceKernel χ D J u - χ.heckeEpsilon * mellinConstant K)
      (s / 2)
      (thetaSurfaceFactor χ J *
        ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
          ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K) := by
  let q := thetaRadialDegree χ
  let σ := χ.heckeScale J
  let g (u : ℝ) : ℂ := χ.heckeMellinKernel D J (u * σ) - χ.heckeEpsilon * mellinConstant K
  let k : ℂ := (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
    ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
      (χ.harmonicExponent w : ℝ)) / 2) : ℝ)
  let G : ℂ := ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
    ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K
  have hσ : 0 < σ := χ.heckeScale_pos J
  have hd : HasMellin g (s / 2 + (q : ℂ))
      (((σ : ℂ) ^ (-(s / 2 + (q : ℂ)))) • (k * (σ : ℂ) ^ (s / 2) * G)) :=
    (χ.hasMellin_heckeMellinKernel_sub J hD hs).comp_mul_right hσ
  have hcoeff : (((σ : ℂ) ^ (-(s / 2 + (q : ℂ)))) • (k * (σ : ℂ) ^ (s / 2) * G)) =
      thetaSurfaceFactor χ J * G := by
    have hpow : (σ : ℂ) ^ (-(s / 2 + (q : ℂ))) * (σ : ℂ) ^ (s / 2) = (σ : ℂ) ^ (-(q : ℂ)) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hσ.ne')]
      congr 1
      ring
    calc
      _ = k * ((σ : ℂ) ^ (-(s / 2 + (q : ℂ))) * (σ : ℂ) ^ (s / 2)) * G := by
        simp only [smul_eq_mul]
        ring
      _ = _ := by
        rw [hpow]
        change k * (σ : ℂ) ^ (-(q : ℂ)) * G = k * ((σ ^ (-q) : ℝ) : ℂ) * G
        rw [ofReal_cpow hσ.le, ofReal_neg]
  have hshift : HasMellin (fun u ↦ (u : ℂ) ^ (q : ℂ) • g u) (s / 2)
      (thetaSurfaceFactor χ J * G) :=
    ⟨MellinConvergent.cpow_smul.mpr hd.1, (mellin_cpow_smul _ _ _).trans (hd.2.trans hcoeff)⟩
  refine (TauCeti.hasMellin_congr fun t (ht : 0 < t) ↦ ?_).mp hshift
  rw [weightedSurfaceKernel_sub_const χ J D t, ofReal_cpow ht.le, smul_eq_mul]

open scoped Classical in
/-- The meromorphic continuation of the weighted primitive ray theta cone integral. -/
def rayThetaConeContinuation (χ : Grossencharacter K 𝔪)
    [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (A : (Ideal (𝓞 K))⁰)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (D : Set (realSpace K)) (s : ℂ) : ℂ :=
  let J := FractionalIdeal.mk0 K A
  twoEndpointMellin (weightedSurfaceKernel χ D J) (χ.heckeEpsilon * mellinConstant K)
    (weightedSurfaceKernelZeroMode χ A r D) (1 / 2) (s / 2) / thetaSurfaceFactor χ J

open scoped Classical in
theorem meromorphic_rayThetaConeContinuation
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) :
    Meromorphic (rayThetaConeContinuation χ A r D) := by
  let J := FractionalIdeal.mk0 K A
  have h := meromorphic_twoEndpointMellin (weightedSurfaceKernel χ D J) _
    (weightedSurfaceKernelZeroMode χ A r D) (1 / 2)
    ((continuousOn_weightedSurfaceKernel χ J hD).locallyIntegrableOn measurableSet_Ioi)
    (isBigO_weightedSurfaceKernel_sub_zeroMode_atZero χ hcond A hAM r hr hD)
    (isBigO_weightedSurfaceKernel_sub_const_atTop χ J hD)
  intro s
  exact ((h (s / 2)).comp_analyticAt (g := fun t : ℂ ↦ t / 2) (analyticAt_id.div_const (c := (2 : ℂ)))).fun_div
    analyticAt_const.meromorphicAt

open scoped Classical in
theorem analyticAt_rayThetaConeContinuation
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) : AnalyticAt ℂ (rayThetaConeContinuation χ A r D) s := by
  let J := FractionalIdeal.mk0 K A
  have h := analyticAt_twoEndpointMellin (weightedSurfaceKernel χ D J) _
    (weightedSurfaceKernelZeroMode χ A r D) (1 / 2)
    ((continuousOn_weightedSurfaceKernel χ J hD).locallyIntegrableOn measurableSet_Ioi)
    (isBigO_weightedSurfaceKernel_sub_zeroMode_atZero χ hcond A hAM r hr hD)
    (isBigO_weightedSurfaceKernel_sub_const_atTop χ J hD)
    (div_ne_zero hs0 two_ne_zero) (fun hz ↦ hs1 (by linear_combination 2 * hz))
  exact (h.comp (f := fun t : ℂ ↦ t / 2) (analyticAt_id.div_const (c := (2 : ℂ)))).fun_div
    analyticAt_const (thetaSurfaceFactor_ne_zero χ J)

open scoped Classical in
theorem rayThetaConeContinuation_eq_integral
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    rayThetaConeContinuation χ A r D s =
      ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
        ((χ.archWeight y : ℂ) * (χ.heckeTheta (FractionalIdeal.mk0 K A) y - χ.heckeEpsilon)) ∂archHaar K := by
  let J := FractionalIdeal.mk0 K A
  have hs0 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hs1 : 0 < (s / 2 - (1 / 2 : ℂ)).re := by rw [sub_re, div_ofNat_re, div_ofNat_re, one_re]; linarith
  have h := hasMellin_twoEndpointMellin (weightedSurfaceKernel χ D J) _
    (weightedSurfaceKernelZeroMode χ A r D) (1 / 2)
    ((continuousOn_weightedSurfaceKernel χ J hD).locallyIntegrableOn measurableSet_Ioi)
    (isBigO_weightedSurfaceKernel_sub_zeroMode_atZero χ hcond A hAM r hr hD)
    (isBigO_weightedSurfaceKernel_sub_const_atTop χ J hD)
    hs0 hs1
  have heq := h.2.symm.trans (hasMellin_weightedSurfaceKernel_sub_const χ J hD hs).2
  dsimp only [rayThetaConeContinuation]
  rw [heq, mul_div_cancel_left₀ _ (thetaSurfaceFactor_ne_zero χ J)]

end RayTheta
end ERH
