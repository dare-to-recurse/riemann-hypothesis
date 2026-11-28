module

public import ERH.RayThetaCone
public import ERH.RayThetaMellin
public import ERH.FiniteOrderHecke
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Meromorphic continuation for primitive finite-order Hecke L-functions -/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace ERH
section HeckeContinuation

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField nonZeroDivisors Real

universe u

variable {K : Type u} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Every ordinary ideal class has an integral representative prime to the modulus. -/
theorem exists_integralIdeal_representative_primeTo (𝔪 : Modulus K) (c : ClassGroup (𝓞 K)) :
    ∃ A : (Ideal (𝓞 K))⁰, 𝔪.IsCoprimeTo (A : Ideal (𝓞 K)) ∧ ClassGroup.mk0 A = c := by
  obtain ⟨d, hd⟩ := rayClassToClassGroup_surjective 𝔪 c
  obtain ⟨B, hB⟩ := idealClass_surjective 𝔪 d
  have hcop := Modulus.mem_integralIdealsPrimeTo.mp B.property
  let A : (Ideal (𝓞 K))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩
  refine ⟨A, hcop, ?_⟩
  rw [← hd, ← hB, idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 K]
  congr 1
  apply Units.ext
  rw [FractionalIdeal.coe_mk0, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]

/-- Representatives of the inverse of each ideal class, chosen prime to the modulus. -/
def rayInverseClassRepresentative (𝔪 : Modulus K) (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (exists_integralIdeal_representative_primeTo 𝔪 c⁻¹).choose

theorem rayInverseClassRepresentative_coprime (𝔪 : Modulus K) (c : ClassGroup (𝓞 K)) :
    𝔪.IsCoprimeTo (rayInverseClassRepresentative 𝔪 c : Ideal (𝓞 K)) :=
  (exists_integralIdeal_representative_primeTo 𝔪 c⁻¹).choose_spec.1

theorem rayInverseClassRepresentative_class (𝔪 : Modulus K) (c : ClassGroup (𝓞 K)) :
    (ClassGroup.mk K (FractionalIdeal.mk0 K (rayInverseClassRepresentative 𝔪 c)))⁻¹ = c := by
  rw [ClassGroup.mk_mk0, rayInverseClassRepresentative,
    (exists_integralIdeal_representative_primeTo 𝔪 c⁻¹).choose_spec.2, inv_inv]

theorem rayInverseClassRepresentative_isCoprime (𝔪 : Modulus K) (c : ClassGroup (𝓞 K)) :
    IsCoprime (rayInverseClassRepresentative 𝔪 c : Ideal (𝓞 K)) 𝔪.finitePart :=
  Ideal.isCoprime_iff_sup_eq.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (rayInverseClassRepresentative_coprime 𝔪 c)).2

/-- A chosen residue section in each integral representative. -/
def rayInverseClassResidueLift (𝔪 : Modulus K) (c : ClassGroup (𝓞 K)) :
    𝓞 K ⧸ 𝔪.finitePart → (rayInverseClassRepresentative 𝔪 c).val :=
  fun q ↦ (ideal_quotient_mk_surjective_of_isCoprime
    (rayInverseClassRepresentative_isCoprime 𝔪 c) q).choose

theorem rayInverseClassResidueLift_spec (𝔪 : Modulus K) (c : ClassGroup (𝓞 K))
    (q : 𝓞 K ⧸ 𝔪.finitePart) :
    Ideal.Quotient.mk 𝔪.finitePart (rayInverseClassResidueLift 𝔪 c q : 𝓞 K) = q :=
  (ideal_quotient_mk_surjective_of_isCoprime (rayInverseClassRepresentative_isCoprime 𝔪 c) q).choose_spec

theorem rayIdealWeight_ne_zero (η : RayClassCharacter 𝔪) {A : Ideal (𝓞 K)}
    (hA : 𝔪.IsCoprimeTo A) : η.toUnitaryIdealWeight.val A ≠ 0 := by
  have hprimeTo : A.IsPrimeTo 𝔪.support :=
    Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp hA)
  rw [RayClassCharacter.val_toUnitaryIdealWeight,
    RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo η hprimeTo]
  exact Units.ne_zero _

open scoped Classical in
/-- The torsion, archimedean gamma, ideal-weight, and norm factors in the cone unfolding. -/
def rayThetaClassNormalizer (η : RayClassCharacter 𝔪) (A : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  let χ := Grossencharacter.ofRayClassCharacter η
  (Units.torsionOrder K : ℂ) *
    (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
    (η.toUnitaryIdealWeight.val A * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (-s))

private theorem archGammaArgument_re_pos (χ : Grossencharacter K 𝔪) {s : ℂ}
    (hs : 0 < s.re) (w : InfinitePlace K) :
    0 < ((mult w : ℂ) * s + (χ.harmonicExponent w : ℂ)).re := by
  simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by exact_mod_cast (InfinitePlace.mult_pos (w := w))) hs) (Nat.cast_nonneg _)

open scoped Classical in
theorem rayThetaClassNormalizer_ne_zero (η : RayClassCharacter 𝔪) {A : (Ideal (𝓞 K))⁰}
    (hA : 𝔪.IsCoprimeTo (A : Ideal (𝓞 K))) {s : ℂ} (hs : 0 < s.re) :
    rayThetaClassNormalizer η A s ≠ 0 := by
  unfold rayThetaClassNormalizer
  refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)) ?_)
    (mul_ne_zero (rayIdealWeight_ne_zero η hA)
      (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr
        (Ideal.absNorm_pos_of_nonZeroDivisors A).ne'))))
  exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
    Gammaℝ_ne_zero_of_re_pos (archGammaArgument_re_pos _ hs w)

private theorem analyticAt_rayThetaClassNormalizer_cpow (A : (Ideal (𝓞 K))⁰) (s : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (-t)) s := by
  refine analyticAt_const.cpow analyticAt_id.neg ?_
  have hA := Ideal.absNorm_pos_of_nonZeroDivisors A
  exact ofReal_mem_slitPlane.mpr (by exact_mod_cast hA)

open scoped Classical in
theorem meromorphic_rayThetaClassNormalizer (η : RayClassCharacter 𝔪) (A : (Ideal (𝓞 K))⁰) :
    Meromorphic (rayThetaClassNormalizer η A) := by
  let χ := Grossencharacter.ofRayClassCharacter η
  intro s
  have hG : MeromorphicAt (fun t : ℂ ↦ ∏ w : InfinitePlace K,
      Gammaℝ (mult w * t + χ.harmonicExponent w)) s :=
    MeromorphicAt.fun_prod fun w _ ↦ (TauCeti.meromorphic_Gammaℝ _).comp_analyticAt
      (g := fun t : ℂ ↦ mult w * t + χ.harmonicExponent w) (by fun_prop)
  exact (analyticAt_const.meromorphicAt.fun_mul hG).fun_mul
    (analyticAt_const.mul (analyticAt_rayThetaClassNormalizer_cpow A s)).meromorphicAt

open scoped Classical in
theorem analyticAt_rayThetaClassNormalizer (η : RayClassCharacter 𝔪) (A : (Ideal (𝓞 K))⁰)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (rayThetaClassNormalizer η A) s := by
  let χ := Grossencharacter.ofRayClassCharacter η
  have hG : AnalyticAt ℂ (fun t : ℂ ↦ ∏ w : InfinitePlace K,
      Gammaℝ (mult w * t + χ.harmonicExponent w)) s :=
    Finset.analyticAt_fun_prod Finset.univ fun w _ ↦
      (analyticAt_Gammaℝ_of_ne_zero (Gammaℝ_ne_zero_of_re_pos
        (archGammaArgument_re_pos χ hs w))).comp
        (f := fun t : ℂ ↦ mult w * t + χ.harmonicExponent w) (by fun_prop)
  exact (analyticAt_const.mul hG).mul (analyticAt_const.mul (analyticAt_rayThetaClassNormalizer_cpow A s))

/-- One ideal-class contribution, with all gamma and representative scalings removed. -/
def primitiveRayHeckeClassContinuation (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)]
    (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  let A := rayInverseClassRepresentative 𝔪 c
  rayThetaConeContinuation (Grossencharacter.ofRayClassCharacter η)
    A (rayInverseClassResidueLift 𝔪 c) (unitFundamentalDomain K) s /
    rayThetaClassNormalizer η A s

private theorem rayGrossencharacter_conductor_eq (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) :
    (Grossencharacter.ofRayClassCharacter η).conductor = 𝔪 :=
  (Grossencharacter.conductor_ofRayClassCharacter η).trans
    ((RayClassCharacter.isPrimitive_iff_conductor_eq η).mp hη)

theorem meromorphic_primitiveRayHeckeClassContinuation
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive)
    (c : ClassGroup (𝓞 K)) : Meromorphic (primitiveRayHeckeClassContinuation η c) :=
  (meromorphic_rayThetaConeContinuation _ (rayGrossencharacter_conductor_eq η hη)
    _ (rayInverseClassRepresentative_isCoprime 𝔪 c) _ (rayInverseClassResidueLift_spec 𝔪 c)
    (isUnitFundamentalDomain_unitFundamentalDomain (K := K))).fun_div
      (meromorphic_rayThetaClassNormalizer η _)

theorem analyticAt_primitiveRayHeckeClassContinuation
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive)
    (c : ClassGroup (𝓞 K)) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (primitiveRayHeckeClassContinuation η c) s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  exact (analyticAt_rayThetaConeContinuation _ (rayGrossencharacter_conductor_eq η hη)
    _ (rayInverseClassRepresentative_isCoprime 𝔪 c) _ (rayInverseClassResidueLift_spec 𝔪 c)
    (isUnitFundamentalDomain_unitFundamentalDomain (K := K)) hs0 hs1).fun_div
      (analyticAt_rayThetaClassNormalizer η _ hs)
      (rayThetaClassNormalizer_ne_zero η (rayInverseClassRepresentative_coprime 𝔪 c) hs)

/-- On absolute convergence, a normalized cone contributes exactly the Dirichlet sum over
one ordinary ideal class. -/
theorem primitiveRayHeckeClassContinuation_eq_tsum
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive)
    (c : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    primitiveRayHeckeClassContinuation η c s =
      ∑' B : {B : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 B = c},
        TauCeti.idealTerm K η.toUnitaryIdealWeight.toIdealArithmeticFunction s B.val := by
  let χ := Grossencharacter.ofRayClassCharacter η
  let A := rayInverseClassRepresentative 𝔪 c
  let r := rayInverseClassResidueLift 𝔪 c
  let D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  have hnormalizer := rayThetaClassNormalizer_ne_zero η (rayInverseClassRepresentative_coprime 𝔪 c)
    (zero_lt_one.trans hs)
  have hCone := rayThetaConeContinuation_eq_integral χ (rayGrossencharacter_conductor_eq η hη)
    A (rayInverseClassRepresentative_isCoprime 𝔪 c) r (rayInverseClassResidueLift_spec 𝔪 c) hD hs
  have hUnfold := integral_unitCone_weightedHeckeTheta_sub_eq_rayClassSum η hη A hD hs
  change rayThetaConeContinuation χ A r D s / rayThetaClassNormalizer η A s = _
  rw [hCone]
  simp_rw [mul_assoc] at hUnfold ⊢
  have h := hUnfold
  -- Compare the two summand normalizations before cancelling the outer factors.
  rw [div_eq_iff hnormalizer]
  trans rayThetaClassNormalizer η A s *
    ∑' B : {B : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 B = c},
      η.toUnitaryIdealWeight.val B.val * (Ideal.absNorm (B.val : Ideal (𝓞 K)) : ℂ) ^ (-s)
  · unfold rayThetaClassNormalizer
    dsimp only
    rw [rayInverseClassRepresentative_class 𝔪 c] at h
    simpa only [mul_assoc] using h
  · rw [mul_comm]
    congr 1
    refine tsum_congr fun B ↦ ?_
    rw [TauCeti.idealTerm_def, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      cpow_neg, div_eq_mul_inv]

/-- The genuine primitive Hecke continuation obtained by summing the normalized ordinary
ideal-class contributions. -/
def primitiveRayHeckeContinuation (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)]
    (s : ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), primitiveRayHeckeClassContinuation η c s

theorem meromorphic_primitiveRayHeckeContinuation
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive) :
    Meromorphic (primitiveRayHeckeContinuation η) :=
  fun s ↦ MeromorphicAt.fun_sum fun c _ ↦ meromorphic_primitiveRayHeckeClassContinuation η hη c s

theorem analyticAt_primitiveRayHeckeContinuation
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (primitiveRayHeckeContinuation η) s :=
  Finset.analyticAt_fun_sum _ fun c _ ↦ analyticAt_primitiveRayHeckeClassContinuation η hη c hs hs1

/-- In the half-plane of absolute convergence, the summed theta continuation is the
norm-regrouped Dirichlet series of the primitive ray class character. -/
theorem primitiveRayHeckeContinuation_eq_LSeries
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive)
    {s : ℂ} (hs : 1 < s.re) :
    primitiveRayHeckeContinuation η s =
      LSeries (TauCeti.normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  let F := TauCeti.idealTerm K η.toUnitaryIdealWeight.toIdealArithmeticFunction s
  have hF : Summable F := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re _ hs
  have hsum := (hF.hasSum.tsum_fiberwise (ClassGroup.mk0 (R := 𝓞 K))).tsum_eq
  rw [tsum_fintype] at hsum
  calc
    _ = ∑ c : ClassGroup (𝓞 K), ∑' B : {B : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 B = c}, F B.val :=
      Finset.sum_congr rfl fun c _ ↦ primitiveRayHeckeClassContinuation_eq_tsum η hη c hs
    _ = ∑' B, F B := hsum
    _ = _ := (TauCeti.LSeries_normCoeff K hF).symm

theorem heckeLFunctionC_eq_toMeromorphicNFOn_primitiveRayHeckeContinuation
    (η : RayClassCharacter 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hη : η.IsPrimitive) :
    heckeLFunctionC η = toMeromorphicNFOn (primitiveRayHeckeContinuation η) univ := by
  rw [heckeLFunctionC_def]
  refine TauCeti.meromorphicContinuation_eq_toMeromorphicNFOn
    (meromorphic_primitiveRayHeckeContinuation η hη)
    (fun s hs ↦ analyticAt_primitiveRayHeckeContinuation η hη (zero_lt_one.trans hs) ?_)
    (fun _ hs ↦ primitiveRayHeckeContinuation_eq_LSeries η hη hs)
  rintro rfl
  simp at hs

/-- The canonical Hecke L-function of every primitive ray class character is a genuine
continuation of its absolutely convergent Dirichlet series. -/
theorem hasHeckeContinuation_of_isPrimitive (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) :
    HasHeckeContinuation η := by
  let : Fintype (𝓞 K ⧸ 𝔪.finitePart) := Fintype.ofFinite _
  intro s hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [heckeLFunctionC_eq_toMeromorphicNFOn_primitiveRayHeckeContinuation η hη,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_primitiveRayHeckeContinuation η hη)
      (analyticAt_primitiveRayHeckeContinuation η hη (zero_lt_one.trans hs) h1)]
  exact primitiveRayHeckeContinuation_eq_LSeries η hη hs

/-- The canonical primitive Hecke L-function is analytic in the open right half-plane
away from one, in particular throughout the critical strip. -/
theorem analyticAt_heckeLFunctionC_of_isPrimitive (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : AnalyticAt ℂ (heckeLFunctionC η) s := by
  let : Fintype (𝓞 K ⧸ 𝔪.finitePart) := Fintype.ofFinite _
  let U : Set ℂ := {t | 0 < t.re ∧ t ≠ 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ne
  have hEq : EqOn (heckeLFunctionC η) (primitiveRayHeckeContinuation η) U := by
    intro t ht
    have ht0 : 0 < t.re := ht.1
    have ht1 : t ≠ 1 := ht.2
    exact (congrFun (heckeLFunctionC_eq_toMeromorphicNFOn_primitiveRayHeckeContinuation η hη) t).trans
      (TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_primitiveRayHeckeContinuation η hη)
        (analyticAt_primitiveRayHeckeContinuation η hη ht0 ht1))
  exact (analyticAt_congr (hEq.eventuallyEq_of_mem (hU.mem_nhds ⟨hs, hs1⟩))).mpr
    (analyticAt_primitiveRayHeckeContinuation η hη hs hs1)

/-- Every primitive finite-order Hecke L-function continues meromorphically and is
holomorphic throughout the open critical strip. -/
theorem hasPrimitiveHeckeContinuation (K : Type*) [Field K] [NumberField K] :
    HasPrimitiveHeckeContinuation K := by
  intro 𝔪 η hη
  refine ⟨hasHeckeContinuation_of_isPrimitive η hη, fun s hs ↦ ?_⟩
  exact analyticAt_heckeLFunctionC_of_isPrimitive η hη hs.1
    (by rintro rfl; simp at hs)

/-- The canonical continuation agrees with the defining series for every ray presentation. -/
theorem hasHeckeContinuation (η : RayClassCharacter 𝔪) : HasHeckeContinuation η := by
  rw [← PrimitiveRayClassCharacter.induced_character_of η, hasHeckeContinuation_induced_iff]
  exact hasHeckeContinuation_of_isPrimitive _ (PrimitiveRayClassCharacter.of η).isPrimitive

/-- Absolute convergence of the Euler product gives nonvanishing in the initial half-plane. -/
theorem heckeLFunctionC_ne_zero_of_one_lt_re (η : RayClassCharacter 𝔪) {s : ℂ}
    (hs : 1 < s.re) : heckeLFunctionC η s ≠ 0 := by
  rw [heckeLFunctionC_eq_LSeries_of_hasHeckeContinuation η (hasHeckeContinuation η) hs]
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re η.toUnitaryIdealWeight hs
  simp only [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    RayClassCharacter.val_toUnitaryIdealWeight] at hsum ⊢
  exact η.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum

/-- The continued Hecke function has finite meromorphic order at every point. -/
theorem meromorphicOrderAt_heckeLFunctionC_ne_top (η : RayClassCharacter 𝔪) (s : ℂ) :
    meromorphicOrderAt (heckeLFunctionC η) s ≠ ⊤ := by
  have h₂ : 1 < (2 : ℂ).re := by norm_num
  have h := meromorphicNFOn_heckeLFunctionC η
  have ho := (h (mem_univ (2 : ℂ))).meromorphicOrderAt_eq_zero_iff.mpr
    (heckeLFunctionC_ne_zero_of_one_lt_re η h₂)
  exact h.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 2) (mem_univ s) (by rw [ho]; simp)

/-- A ray presentation is holomorphic on the open right half-plane away from one, with its
finite Euler correction included. -/
theorem analyticAt_heckeLFunctionC (η : RayClassCharacter 𝔪) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) : AnalyticAt ℂ (heckeLFunctionC η) s :=
  analyticAt_heckeLFunctionC_of_primitive η
    (analyticAt_heckeLFunctionC_of_isPrimitive _ (PrimitiveRayClassCharacter.of η).isPrimitive hs hs1)

end HeckeContinuation
end ERH
