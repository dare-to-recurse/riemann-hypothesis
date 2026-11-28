module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel

/-! # Small-radius decay for the nonzero terms of a weighted theta expansion -/

public noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Topology Pointwise

namespace ERH

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The nonzero terms of a dual theta expansion, with its archimedean weight. -/
def weightedThetaNonzero (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) (a : L → ℂ) (y : realSpace K) : ℂ :=
  (χ.archWeight y : ℂ) * ∑' z : {z : L // z ≠ 0},
    a z.val * χ.harmonicFactor (z.val : mixedSpace K) * archGaussian y (z.val : mixedSpace K)

theorem weightedThetaNonzero_def (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) (a : L → ℂ) (y : realSpace K) :
    weightedThetaNonzero χ L a y = (χ.archWeight y : ℂ) * ∑' z : {z : L // z ≠ 0},
      a z.val * χ.harmonicFactor (z.val : mixedSpace K) * archGaussian y (z.val : mixedSpace K) := by
  rw [weightedThetaNonzero]

/-- For bounded coefficients, the weighted theta series without its zero term is bounded by
the ordinary centered theta series at half the parameter. -/
theorem exists_norm_weightedThetaNonzero_le (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] {a : L → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ z, ‖a z‖ ≤ B) :
    ∃ C ≥ 0, ∀ (y : realSpace K), (∀ w, 0 < y w) →
      ‖weightedThetaNonzero χ L a y‖ ≤ C * ‖latticeTheta L ((1 / 2 : ℝ) • y) - 1‖ := by
  obtain ⟨C, hC, hbound⟩ := χ.exists_norm_archWeight_mul_harmonicFactor_mul_archGaussian_le
  refine ⟨B * C, mul_nonneg hB hC, fun y hy ↦ ?_⟩
  let z := (1 / 2 : ℝ) • y
  have hz (w : InfinitePlace K) : 0 < z w := mul_pos (by norm_num) (hy w)
  let g : {x : L // x ≠ 0} → ℝ := fun x ↦ ‖archGaussian z (x.val : mixedSpace K)‖
  have hg : Summable g := (summable_norm_archGaussian L z hz).subtype _
  have hg_eq : ‖latticeTheta L z - 1‖ = ∑' x, g x := by
    rw [latticeTheta_eq_one_add _ z hz, add_sub_cancel_left]
    simp only [g, archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    rw [← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  rw [weightedThetaNonzero, ← tsum_mul_left]
  change _ ≤ (B * C) * ‖latticeTheta L z - 1‖
  rw [hg_eq, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hg.mul_left (B * C)).hasSum fun x ↦ ?_
  have hx := hbound y hy (x.val : mixedSpace K)
  calc
    _ = ‖a x.val‖ * ‖(χ.archWeight y : ℂ) * χ.harmonicFactor (x.val : mixedSpace K) *
        archGaussian y (x.val : mixedSpace K)‖ := by simp only [norm_mul]; ring
    _ ≤ B * (C * g x) :=
      mul_le_mul (ha x.val) hx (norm_nonneg _) hB
    _ = (B * C) * g x := by ring

/-- Uniform stretched-exponential decay of the weighted nonzero dual terms as the radius
tends to zero. The coefficients may be any bounded functions on the lattice. -/
theorem exists_norm_weightedThetaNonzero_inv_surfaceScale_le (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] {a : L → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ z, ‖a z‖ ≤ B) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ D,
      ‖weightedThetaNonzero χ L a (surfaceScale x u)⁻¹‖ ≤
        C * Real.exp (-c * u ^ (-(Module.finrank ℚ K : ℝ)⁻¹)) := by
  obtain ⟨A, hA, hmajorant⟩ := exists_norm_weightedThetaNonzero_le χ L hB ha
  obtain ⟨c, hc, C, hC, htheta⟩ := exists_norm_latticeTheta_sub_one_le L
  obtain ⟨b, hb, hDb⟩ := exists_pos_le_of_isBounded_normOneSurface hD.inv.isBounded hD.inv.subset
  let d : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have hb2 : 0 < b / 2 := half_pos hb
  have ht : Tendsto (fun u : ℝ ↦ (b / 2) * u ^ (-d)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hd)).const_mul_atTop hb2
  refine ⟨c * (b / 2), mul_pos hc hb2, A * C, mul_nonneg hA hC, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 1, self_mem_nhdsWithin] with u hu hu0 x hx
  have hu_pos : 0 < u := hu0
  have hxinv : x⁻¹ ∈ D⁻¹ := by simpa using hx
  have hy : ∀ w, 0 < ((surfaceScale x u)⁻¹ : realSpace K) w :=
    fun w ↦ inv_pos.mpr (surfaceScale_pos (mem_normOneSurface.mp (hD.subset hx)).1 hu_pos w)
  have hpoint (w : InfinitePlace K) : (b / 2) * u ^ (-d) ≤
      (((1 / 2 : ℝ) • (surfaceScale x u)⁻¹) : realSpace K) w := by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.inv_apply, surfaceScale_apply, mul_inv_rev]
    rw [← Real.rpow_neg hu_pos.le]
    rw [one_div, show (1 / (Module.finrank ℚ K : ℝ)) = d by simp [d, one_div]]
    have hb_le : b ≤ (x w)⁻¹ := hDb x⁻¹ hxinv w
    calc
      (b / 2) * u ^ (-d) = 2⁻¹ * (u ^ (-d) * b) := by ring
      _ ≤ _ := by gcongr
  exact (hmajorant _ hy).trans ((mul_le_mul_of_nonneg_left (htheta _ hu _ hpoint) hA).trans_eq (by
    rw [← mul_assoc, neg_mul, ← mul_assoc, ← neg_mul]))

end ERH
