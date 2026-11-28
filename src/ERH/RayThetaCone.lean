module

public import ERH.RayTheta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Unfolding
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.Countable

/-! # Absolute convergence of the weighted theta integral on a unit cone -/

public noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone TauCeti.NumberField.mixedEmbedding
  TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField nonZeroDivisors

namespace ERH

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The nonzero elements of an invertible fractional ideal. -/
abbrev NonzeroIdealPoint (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  {a : (I : Submodule (𝓞 K) K) // a ≠ 0}

private def nonzeroIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    NonzeroIdealPoint I ≃ {x : idealLattice K I // x ≠ 0} :=
  Equiv.subtypeEquiv (idealLatticeEquiv I) fun a ↦ by
    simp only [ne_eq, ← Submodule.coe_eq_zero, coe_idealLatticeEquiv, map_eq_zero]

private theorem norm_latticeTheta_sub_one_eq_tsum_norm
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ‖latticeTheta (idealLattice K I) y - 1‖ =
      ∑' a : NonzeroIdealPoint I, ‖archGaussian y (mixedEmbedding K (a.val : K))‖ := by
  rw [latticeTheta_eq_one_add _ y hy, add_sub_cancel_left, ← (nonzeroIdealLatticeEquiv I).tsum_eq]
  simp only [nonzeroIdealLatticeEquiv, Equiv.subtypeEquiv_apply, coe_idealLatticeEquiv,
    archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]

/-- Absolute convergence of the weighted ray-theta integrals over the nonzero points of an ideal. -/
theorem summable_setIntegral_norm_weightedThetaSummand (χ : Grossencharacter K 𝔪)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    Summable fun a : NonzeroIdealPoint I ↦
      ∫ y in unitCone D, ‖weightedThetaSummand χ s (a.val : K) y‖ ∂archHaar K := by
  classical
  obtain ⟨C, hC, hbound⟩ := χ.exists_norm_archWeight_mul_harmonicFactor_mul_archGaussian_le
  let μ := (archHaar K).restrict (unitCone D)
  let F : NonzeroIdealPoint I → realSpace K → ℂ := fun a ↦ weightedThetaSummand χ s (a.val : K)
  have hF (a : NonzeroIdealPoint I) : Integrable (F a) μ :=
    (integrable_weightedThetaSummand χ (zero_lt_one.trans hs)
      (Submodule.coe_eq_zero.not.mpr a.property)).integrableOn
  let G : realSpace K → ℝ := fun y ↦ C * ‖(archNorm y : ℂ) ^ (s / 2) *
    (latticeTheta (idealLattice K I) ((1 / 2 : ℝ) • y) - 1)‖
  have hG : Integrable G μ :=
    (integrableOn_unitCone_archNorm_cpow_mul_latticeTheta_smul_sub_one I hD hs
      (c := 1 / 2) (by norm_num)).norm.const_mul C
  change Summable fun a ↦ ∫ y, ‖F a y‖ ∂μ
  refine summable_of_sum_le (c := ∫ y, G y ∂μ) (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
  intro T
  rw [← integral_finsetSum T (fun a _ ↦ (hF a).norm)]
  refine integral_mono_ae (integrable_finsetSum T fun a _ ↦ (hF a).norm) hG ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCone hD.measurableSet)] with y hy
  have hypos := (mem_unitCone.mp hy).1
  have hhalf : ∀ w, 0 < (((1 / 2 : ℝ) • y) w) :=
    fun w ↦ mul_pos (by norm_num) (hypos w)
  let g : NonzeroIdealPoint I → ℝ := fun a ↦
    ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K (a.val : K))‖
  have hg : Summable g := by
    simpa only [g, Function.comp_def, nonzeroIdealLatticeEquiv, Equiv.subtypeEquiv_apply,
      coe_idealLatticeEquiv] using (nonzeroIdealLatticeEquiv I).summable_iff.mpr
        ((summable_norm_archGaussian (idealLattice K I) _ hhalf).subtype (fun a ↦ a ≠ 0))
  have hFg (a : NonzeroIdealPoint I) : ‖F a y‖ ≤
      C * ‖(archNorm y : ℂ) ^ (s / 2)‖ * g a := by
    have hf : ‖χ.primitive.finiteCharacterField (a.val : K)‖ ≤ 1 :=
      χ.primitive.norm_finiteCharacterField_le _
    have hk := hbound y hypos (mixedEmbedding K (a.val : K))
    simp only [F, weightedThetaSummand, g, norm_mul] at hk ⊢
    calc
      _ = ‖(archNorm y : ℂ) ^ (s / 2)‖ * ‖χ.primitive.finiteCharacterField (a.val : K)‖ *
          (‖(χ.archWeight y : ℂ)‖ * ‖χ.harmonicFactor (mixedEmbedding K (a.val : K))‖ *
            ‖archGaussian y (mixedEmbedding K (a.val : K))‖) := by ring
      _ ≤ ‖(archNorm y : ℂ) ^ (s / 2)‖ * 1 * (C * g a) := by gcongr
      _ = _ := by ring
  calc
    (∑ a ∈ T, ‖F a y‖) ≤ ∑ a ∈ T, C * ‖(archNorm y : ℂ) ^ (s / 2)‖ * g a :=
      Finset.sum_le_sum fun a _ ↦ hFg a
    _ = (C * ‖(archNorm y : ℂ) ^ (s / 2)‖) * ∑ a ∈ T, g a := by rw [Finset.mul_sum]
    _ ≤ (C * ‖(archNorm y : ℂ) ^ (s / 2)‖) * ∑' a, g a :=
      mul_le_mul_of_nonneg_left (hg.sum_le_tsum T fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = G y := by
      dsimp only [G]
      rw [norm_mul, norm_latticeTheta_sub_one_eq_tsum_norm I hhalf, mul_assoc]

/-- Exchange the weighted theta lattice sum with integration over the unit cone. -/
theorem integral_unitCone_weightedHeckeTheta_sub
    (χ : Grossencharacter K 𝔪) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) *
      (χ.heckeTheta I y - χ.heckeEpsilon) ∂archHaar K) =
    ∑' a : NonzeroIdealPoint I, ∫ y in unitCone D, weightedThetaSummand χ s (a.val : K) y
      ∂archHaar K := by
  classical
  let F : NonzeroIdealPoint I → realSpace K → ℂ := fun a ↦ weightedThetaSummand χ s (a.val : K)
  refine (setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet)
    (g := fun y ↦ ∑' a, F a y) fun y hy ↦ ?_).trans
      (integral_tsum_of_summable_integral_norm (fun (a : NonzeroIdealPoint I) ↦
        (integrable_weightedThetaSummand χ (zero_lt_one.trans hs)
          (Submodule.coe_eq_zero.not.mpr a.property)).integrableOn)
        (summable_setIntegral_norm_weightedThetaSummand χ I hD hs)).symm
  have hsumm := χ.summable_finiteCharacterField_mul_harmonicFactor_mul_archGaussian I
    (mem_unitCone.mp hy).1
  rw [χ.heckeTheta_def, add_sub_cancel_left, ← hsumm.sum_add_tsum_subtype_compl {0}]
  simp only [Finset.sum_singleton, Submodule.coe_zero, Grossencharacter.finiteCharacterField_zero,
    zero_mul, zero_add, F, weightedThetaSummand, ← tsum_mul_left]
  let e : {a : (I : Submodule (𝓞 K) K) // a ∉ ({0} : Finset _)} ≃ NonzeroIdealPoint I :=
    Equiv.subtypeEquivRight fun a ↦ by simp
  exact e.tsum_eq (fun a : NonzeroIdealPoint I ↦ weightedThetaSummand χ s (a.val : K) y)

/-- The weighted cone integral is the sum of ray ideal coefficients over the inverse ideal
class, with the norm power and ray weight of the chosen integral representative. -/
theorem integral_unitCone_weightedHeckeTheta_sub_eq_rayClassSum
    (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive)
    (A : (Ideal (𝓞 K))⁰) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    let χ := Grossencharacter.ofRayClassCharacter η
    let I := FractionalIdeal.mk0 K A
    (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) *
      (χ.heckeTheta I y - χ.heckeEpsilon) ∂archHaar K) =
    (Units.torsionOrder K : ℂ) *
      (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
      (η.toUnitaryIdealWeight.val A * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
      ∑' B : {B : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 B = (ClassGroup.mk K I)⁻¹},
        η.toUnitaryIdealWeight.val B.val *
          (Ideal.absNorm (B.val : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  let χ := Grossencharacter.ofRayClassCharacter η
  let I := FractionalIdeal.mk0 K A
  let InvClass := {B : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 B = (ClassGroup.mk K I)⁻¹}
  let e : InvClass × (𝓞 K)ˣ ≃ NonzeroIdealPoint I :=
    (idealLatticeNeZeroEquiv I).trans (nonzeroIdealLatticeEquiv I).symm
  let F : NonzeroIdealPoint I → ℂ := fun a ↦
    ∫ y in unitCone D, weightedThetaSummand χ s (a.val : K) y ∂archHaar K
  have hF : Summable F := (summable_setIntegral_norm_weightedThetaSummand χ I hD hs)
    |>.of_norm_bounded fun a ↦ norm_integral_le_integral_norm _
  have hprod : Summable (F ∘ e) := e.summable_iff.mpr hF
  have he (p : InvClass × (𝓞 K)ˣ) : ((e p).val : K) = (p.2 : K) * coneGen I p.1 := by
    apply mixedEmbedding_injective K
    have heq := congrArg (fun x : {x : idealLattice K I // x ≠ 0} ↦ (x.val : mixedSpace K))
      ((nonzeroIdealLatticeEquiv I).apply_symm_apply (idealLatticeNeZeroEquiv I p))
    change ((nonzeroIdealLatticeEquiv I (e p)).val : mixedSpace K) = _ at heq
    simpa only [nonzeroIdealLatticeEquiv, Equiv.subtypeEquiv_apply, coe_idealLatticeEquiv,
      coe_idealLatticeNeZeroEquiv, map_mul, unitSMul_smul] using heq
  change (∫ y in unitCone D, _ * _ * (χ.heckeTheta I y - χ.heckeEpsilon) ∂archHaar K) = _
  rw [integral_unitCone_weightedHeckeTheta_sub χ I hD hs]
  change ∑' a, F a = _
  rw [← e.tsum_eq F]
  change (∑' p, (F ∘ e) p) = _
  rw [hprod.tsum_prod' fun B ↦
    hprod.comp_injective (Prod.mk_right_injective B), ← tsum_mul_left]
  refine tsum_congr fun B ↦ ?_
  have hmem := coneGen_mem I B
  rw [show (I : FractionalIdeal (𝓞 K)⁰ K) = (A : Ideal (𝓞 K)) from FractionalIdeal.coe_mk0 K A]
    at hmem
  obtain ⟨a, _, ha⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
  have ha0 : a ≠ 0 := fun haz ↦ coneGen_ne_zero I B (by simpa [haz] using ha.symm)
  have hspan : Ideal.span {a} = (A : Ideal (𝓞 K)) * (B.val : Ideal (𝓞 K)) := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [FractionalIdeal.coeIdeal_span_singleton, ha, ← mul_eq_spanSingleton_coneGen I B,
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coe_mk0, mul_comm]
  simp only [Function.comp_def, F, he, ← ha]
  rw [rayClass_tsum_unit_setIntegral_weightedThetaSummand η hη hD (zero_lt_one.trans hs)
    a ha0 A B.val hspan]
  change _ = _
  ring

end ERH
