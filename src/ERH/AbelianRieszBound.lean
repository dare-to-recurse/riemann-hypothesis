module

public import ERH.AbelianFactorization
public import ERH.DirichletRieszBound
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.RieszMellin
import ERH.DedekindZeta
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Analysis.MellinTransform.Uniqueness

/-! # The first Dedekind Riesz remainder for finite abelian extensions of ℚ -/

public noncomputable section

open Complex Filter Finset MeasureTheory NumberField Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Topology

namespace ERH

variable {E : Type} [Field E] [NumberField E] [IsAbelianGalois ℚ E]

private abbrev artinL (ψ : Gal(E/ℚ) →* ℂˣ) :=
  heckeLFunctionC (primitiveArtinRayCharacter ψ)

private theorem artinL_regular_one {ψ : Gal(E/ℚ) →* ℂˣ} (hψ : ψ ≠ 1) :
    AnalyticAt ℂ (artinL ψ) 1 ∧ artinL ψ 1 ≠ 0 := by
  let e := PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter
  let χ := e.symm (primitiveArtinBundle ψ)
  have hχ : χ ≠ 1 := by
    intro h
    apply hψ
    apply (primitiveArtinBundle_eq_one_iff ψ).mp
    have he := congrArg e h
    rwa [e.apply_symm_apply, PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter_one] at he
  have hne := (PrimitiveDirichletCharacter.character_eq_one_iff χ).not.mpr hχ
  have heq : heckeLFunctionC (e χ).character = χ.character.LFunction :=
    funext fun _ ↦ χ.heckeLFunctionC_toPrimitiveRayClassCharacter_apply (.inr hne)
  have he : e χ = primitiveArtinBundle ψ := e.apply_symm_apply _
  rw [he] at heq
  change artinL ψ = _ at heq
  rw [heq]
  exact ⟨χ.character.analyticAt_LFunction (.inr hne),
    χ.character.LFunction_ne_zero_of_one_le_re (.inl hne) (by simp)⟩

open Classical in
private theorem dedekindZetaC_eq_mul_prod_nontrivialArtin {s : ℂ}
    (h₀ : 0 < s.re) (h₁ : s ≠ 1) :
    dedekindZetaC E s =
      dedekindZetaC ℚ s * ∏ ψ ∈ (univ.erase (1 : Gal(E/ℚ) →* ℂˣ)), artinL ψ s := by
  have h := dedekindZetaC_eq_prod_primitiveArtin (K := ℚ) (L := E) h₀ h₁
  rw [← mul_prod_erase _ _ (mem_univ (1 : Gal(E/ℚ) →* ℂˣ)), heckeLFunctionC_primitiveArtin_one] at h
  exact h

private theorem logDeriv_mul_finset_prod {ι : Type*} {t : Finset ι}
    {A : ℂ → ℂ} {L : ι → ℂ → ℂ} {s : ℂ}
    (hA : AnalyticAt ℂ A s) (hA₀ : A s ≠ 0)
    (hL : ∀ i ∈ t, AnalyticAt ℂ (L i) s ∧ L i s ≠ 0) :
    logDeriv (fun z ↦ A z * ∏ i ∈ t, L i z) s =
      logDeriv A s + ∑ i ∈ t, logDeriv (L i) s := by
  rw [logDeriv_fun_mul _ hA₀ (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hL i hi).2)
    hA.differentiableAt (Finset.analyticAt_fun_prod _ (fun i hi ↦ (hL i hi).1)).differentiableAt,
    logDeriv_fun_prod (fun i hi ↦ (hL i hi).2) (fun i hi ↦ (hL i hi).1.differentiableAt)]

open Classical in
/-- The Euler–Kronecker constant of an abelian extension of ℚ is the rational constant
plus the logarithmic derivatives at one of its nontrivial primitive Artin factors. -/
theorem eulerKroneckerConstant_eq_add_sum_primitiveArtin :
    (eulerKroneckerConstant E : ℂ) =
      (eulerKroneckerConstant ℚ : ℂ) +
        ∑ ψ ∈ (univ.erase (1 : Gal(E/ℚ) →* ℂˣ)),
          logDeriv (heckeLFunctionC (primitiveArtinRayCharacter ψ)) 1 := by
  let t := univ.erase (1 : Gal(E/ℚ) →* ℂˣ)
  let A := dedekindZetaPoleRemoved ℚ
  let P : ℂ → ℂ := fun z ↦ A z * ∏ ψ ∈ t, artinL ψ z
  have hL (ψ : Gal(E/ℚ) →* ℂˣ) (hψ : ψ ∈ t) := artinL_regular_one (mem_erase.mp hψ).1
  have hA := analyticAt_dedekindZetaPoleRemoved ℚ 1
  have hP : AnalyticAt ℂ P 1 :=
    hA.fun_mul (Finset.analyticAt_fun_prod _ (fun ψ hψ ↦ (hL ψ hψ).1))
  have hgerm : dedekindZetaPoleRemoved E =ᶠ[𝓝[≠] (1 : ℂ)] P := by
    have hpos : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with z hz hne
    change dedekindZetaPoleRemoved E z =
      dedekindZetaPoleRemoved ℚ z * ∏ ψ ∈ t, artinL ψ z
    rw [dedekindZetaPoleRemoved_apply_of_ne_one E hne,
      dedekindZetaPoleRemoved_apply_of_ne_one ℚ hne,
      dedekindZetaC_eq_mul_prod_nontrivialArtin hz hne, mul_assoc]
  have hE := (analyticAt_dedekindZetaPoleRemoved E 1).continuousAt
  have heq := (hE.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hP.continuousAt).mp hgerm
  have hlog := (logDeriv_congr_nhds heq).eq_of_nhds
  have hsum := logDeriv_mul_finset_prod hA (by simp) hL
  simpa only [A, logDeriv_dedekindZetaPoleRemoved_one] using hlog.trans hsum

open Classical in
private theorem logDeriv_dedekindZetaC_eq_add_sum_primitiveArtin {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv (dedekindZetaC E) s = logDeriv (dedekindZetaC ℚ) s +
      ∑ ψ ∈ (univ.erase (1 : Gal(E/ℚ) →* ℂˣ)), logDeriv (artinL ψ) s := by
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  have hG : EqOn (dedekindZetaC E)
      (fun z ↦ dedekindZetaC ℚ z * ∏ ψ ∈ (univ.erase (1 : Gal(E/ℚ) →* ℂˣ)), artinL ψ z)
      {z | 1 < z.re} := by
    intro z hz
    exact dedekindZetaC_eq_mul_prod_nontrivialArtin (zero_lt_one.trans hz)
      (by rintro rfl; simp at hz)
  have heq := hG.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  refine (logDeriv_congr_nhds heq).eq_of_nhds.trans
    (logDeriv_mul_finset_prod (analyticAt_dedekindZetaC ℚ h₁) ?_ fun ψ _ ↦ ?_)
  · rw [dedekindZetaC_eq_dedekindZeta ℚ hs]
    exact dedekindZeta_ne_zero_of_one_lt_re hs
  · exact ⟨analyticAt_heckeLFunctionC _ (zero_lt_one.trans hs) h₁,
      heckeLFunctionC_ne_zero_of_one_lt_re _ hs⟩

private theorem dedekindRieszMellin_value (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    rieszRemainderMellin (dedekindZetaC K) s =
      (s * (eulerKroneckerConstant K : ℂ) + (s - 1) -
        (logDeriv (dedekindZetaC K) s + (s - 1)⁻¹)) / (s * (s - 1)) := by
  have h₀ : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  have hZ : dedekindZetaC K s ≠ 0 := by
    rw [dedekindZetaC_eq_dedekindZeta K hs]
    exact dedekindZeta_ne_zero_of_one_lt_re hs
  rw [((meromorphic_dedekindZetaC K).rieszRemainderMellin_eq_and_analyticAt h₀ h₁
    (analyticAt_dedekindZetaC K h₁) hZ).1,
    logDerivFinitePart_dedekindZetaC_one, meromorphicOrderAt_dedekindZetaC_one]
  simp only [WithTop.untop₀_coe, Int.cast_neg, Int.cast_one, div_eq_mul_inv]
  ring

private theorem artinRieszMellin_value {ψ : Gal(E/ℚ) →* ℂˣ} (hψ : ψ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    rieszRemainderMellin (artinL ψ) s =
      (s * logDeriv (artinL ψ) 1 - logDeriv (artinL ψ) s) / (s * (s - 1)) := by
  have h₀ : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  have hreg := artinL_regular_one hψ
  have hord := hreg.1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hreg.2
  have hmero := meromorphicOn_univ.mp
    (meromorphicNFOn_heckeLFunctionC (primitiveArtinRayCharacter ψ)).meromorphicOn
  rw [(hmero.rieszRemainderMellin_eq_and_analyticAt h₀ h₁
    (analyticAt_heckeLFunctionC _ (zero_lt_one.trans hs) h₁)
    (heckeLFunctionC_ne_zero_of_one_lt_re _ hs)).1,
    hord, hreg.1.logDerivFinitePart_eq_logDeriv hreg.2]
  simp

open Classical in
private theorem dedekindRieszMellin_eq_sum_artin {s : ℂ} (hs : 1 < s.re) :
    rieszRemainderMellin (dedekindZetaC E) s =
      ∑ ψ : Gal(E/ℚ) →* ℂˣ, rieszRemainderMellin (artinL ψ) s := by
  let t := univ.erase (1 : Gal(E/ℚ) →* ℂˣ)
  have h := sum_erase_add (s := univ) (fun ψ ↦ rieszRemainderMellin (artinL ψ) s)
    (mem_univ (1 : Gal(E/ℚ) →* ℂˣ))
  rw [← h, show artinL (1 : Gal(E/ℚ) →* ℂˣ) = dedekindZetaC ℚ from
    heckeLFunctionC_primitiveArtin_one, dedekindRieszMellin_value E hs,
    dedekindRieszMellin_value ℚ hs, eulerKroneckerConstant_eq_add_sum_primitiveArtin,
    logDeriv_dedekindZetaC_eq_add_sum_primitiveArtin hs]
  have hψ (ψ : Gal(E/ℚ) →* ℂˣ) (hp : ψ ∈ t) :=
    artinRieszMellin_value (mem_erase.mp hp).1 hs
  change _ = (∑ ψ ∈ t, rieszRemainderMellin (artinL ψ) s) + _
  rw [Finset.sum_congr rfl hψ, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem integral_dedekindRieszRemainder_mul_cpow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    (∫ y in Ioi (1 : ℝ), (1 : PrimitiveRayClassCharacter K).rieszRemainder y *
      (y : ℂ) ^ (-s - 1)) = rieszRemainderMellin (dedekindZetaC K) s := by
  simpa only [PrimitiveRayClassCharacter.rieszRemainder_one, ofReal_sub, ofReal_mul,
    ofReal_add, ofReal_one, mul_comm] using
    (integrableOn_and_integral_rieszSum_normCoeff_vonMangoldt_add_mul_cpow K hs).2

private theorem integral_ratRieszRemainder_mul_cpow (χ : PrimitiveRayClassCharacter ℚ)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ y in Ioi (1 : ℝ), χ.rieszRemainder y * (y : ℂ) ^ (-s - 1)) =
      rieszRemainderMellin (heckeLFunctionC χ.character) s := by
  obtain ⟨ψ, rfl⟩ := PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter.surjective χ
  simp only [primitiveRayClassRieszRemainder_rat_eq_dirichlet, Equiv.symm_apply_apply,
    PrimitiveDirichletCharacter.rieszRemainderMellin_toPrimitiveRayClassCharacter,
    PrimitiveDirichletCharacter.integral_rieszRemainder_mul_cpow _ hs]

open Classical in
/-- The first Dedekind Riesz remainder is the sum of the primitive rational ray
class remainders of its abelian factors, with the main terms included. -/
theorem dedekindRieszRemainder_eq_sum_primitiveArtin (y : ℝ) (hy : 1 ≤ y) :
    (1 : PrimitiveRayClassCharacter E).rieszRemainder y =
      ∑ ψ : Gal(E/ℚ) →* ℂˣ, (primitiveArtinBundle ψ).rieszRemainder y := by
  let R := (1 : PrimitiveRayClassCharacter E).rieszRemainder
  let A (ψ : Gal(E/ℚ) →* ℂˣ) := (primitiveArtinBundle ψ).rieszRemainder
  let S : ℝ → ℂ := fun x ↦ ∑ ψ : Gal(E/ℚ) →* ℂˣ, A ψ x
  have hS : Continuous S :=
    continuous_finsetSum _ (fun ψ _ ↦ (primitiveArtinBundle ψ).continuous_rieszRemainder)
  have hA (s : ℂ) (hs : 1 < s.re) (ψ : Gal(E/ℚ) →* ℂˣ) :
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) • A ψ x) (Ioi 1) := by
    simpa only [A, smul_eq_mul, mul_comm] using
      (primitiveArtinBundle ψ).integrableOn_rieszRemainder_mul_cpow hs
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one
    (PrimitiveRayClassCharacter.continuous_rieszRemainder _).continuousOn hS.continuousOn ?_ ?_ ?_ hy
  · simpa only [R, ofReal_ofNat, smul_eq_mul, mul_comm] using
      (1 : PrimitiveRayClassCharacter E).integrableOn_rieszRemainder_mul_cpow (s := 2) (by norm_num)
  · simpa only [S, ofReal_ofNat, Finset.smul_sum, IntegrableOn] using
      integrable_finsetSum univ (fun ψ _ ↦ hA 2 (by norm_num) ψ)
  · intro s hs
    have hs' : 1 < s.re := by rw [hs]; norm_num
    simp only [S, Finset.smul_sum]
    rw [integral_finsetSum _ (fun ψ _ ↦ hA s hs' ψ)]
    have hR : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) • R x) =
        rieszRemainderMellin (dedekindZetaC E) s := by
      simpa only [R, smul_eq_mul, mul_comm] using integral_dedekindRieszRemainder_mul_cpow E hs'
    rw [hR, dedekindRieszMellin_eq_sum_artin hs']
    exact Finset.sum_congr rfl fun ψ _ ↦ by
      simpa only [A, smul_eq_mul, mul_comm] using
        (integral_ratRieszRemainder_mul_cpow (primitiveArtinBundle ψ) hs').symm

private theorem exists_norm_dedekindRieszRemainder_le_of_isAbelianGalois_small :
    ∃ C ≥ 0, ∀ y ≥ 1, ‖(1 : PrimitiveRayClassCharacter E).rieszRemainder y‖ ≤ C * y ^ (1 / 2 : ℝ) := by
  classical
  choose C hC₀ hC using fun ψ : Gal(E/ℚ) →* ℂˣ ↦
    exists_norm_primitiveRayClassRieszRemainder_rat_le (primitiveArtinBundle ψ)
  refine ⟨∑ ψ, C ψ, Finset.sum_nonneg (fun ψ _ ↦ hC₀ ψ), fun y hy ↦ ?_⟩
  rw [dedekindRieszRemainder_eq_sum_primitiveArtin y hy, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ ↦ hC ψ y hy)

/-- Rationally isomorphic fields have the same first Dedekind Riesz remainder on
the upper ray, since the Mellin expression depends only on the continued zeta function. -/
theorem dedekindRieszRemainder_eqOn_of_algEquiv
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) :
    EqOn (1 : PrimitiveRayClassCharacter K).rieszRemainder
      (1 : PrimitiveRayClassCharacter L).rieszRemainder (Ici 1) := by
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one
    (PrimitiveRayClassCharacter.continuous_rieszRemainder _).continuousOn
    (PrimitiveRayClassCharacter.continuous_rieszRemainder _).continuousOn ?_ ?_ ?_
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      (1 : PrimitiveRayClassCharacter K).integrableOn_rieszRemainder_mul_cpow (s := 2) (by norm_num)
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      (1 : PrimitiveRayClassCharacter L).integrableOn_rieszRemainder_mul_cpow (s := 2) (by norm_num)
  · intro s hs
    have hs' : 1 < s.re := by rw [hs]; norm_num
    have hK := integral_dedekindRieszRemainder_mul_cpow K hs'
    rw [dedekindZetaC_eq_of_algEquiv e] at hK
    simpa only [smul_eq_mul, mul_comm] using
      hK.trans (integral_dedekindRieszRemainder_mul_cpow L hs').symm

/-- Each fixed abelian number field over ℚ has a square-root bound on its first
Dedekind Riesz remainder, with a constant depending on the field. -/
theorem exists_norm_dedekindRieszRemainder_le_of_isAbelianGalois
    (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ C ≥ 0, ∀ y ≥ 1, ‖(1 : PrimitiveRayClassCharacter K).rieszRemainder y‖ ≤ C * y ^ (1 / 2 : ℝ) := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃ₐ[ℚ] K := Shrink.algEquiv ℚ K
  have : NumberField (Shrink.{0} K) :=
    NumberField.of_ringEquiv K (Shrink.{0} K) e.symm.toRingEquiv
  have : IsAbelianGalois ℚ (Shrink.{0} K) := IsAbelianGalois.of_algHom e.toAlgHom
  obtain ⟨C, hC₀, hC⟩ := exists_norm_dedekindRieszRemainder_le_of_isAbelianGalois_small
    (E := Shrink.{0} K)
  refine ⟨C, hC₀, fun y hy ↦ ?_⟩
  rw [← dedekindRieszRemainder_eqOn_of_algEquiv e hy]
  exact hC y hy

end ERH
