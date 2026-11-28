module

public import ERH.FixedFieldEulerProduct
public import ERH.SymmetricThreeConjugation
import ERH.DedekindZeta
import ERH.SymmetricThreeCosets
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Complex.Convex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup

/-! # The zeta identity for the nonnormal cubic field in an S₃ extension -/

public section

open Equiv.Perm Filter IntermediateField IsDedekindDomain MulAction NumberField Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField Topology

namespace ERH

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- The Euler products give the zeta relation for the sextic, quadratic and cubic fields
on the half-plane of absolute convergence. -/
theorem dedekindZeta_s3_relation (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3)
    (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta E s * dedekindZeta ℚ s ^ 2 =
      dedekindZeta (s3QuadraticField e) s * dedekindZeta (s3CubicField e a) s ^ 2 := by
  let A := (alternatingGroup (Fin 3)).comap e.toMonoidHom
  let H := (stabilizer (Equiv.Perm (Fin 3)) a).comap e.toMonoidHom
  have hp (T : Subgroup Gal(E/ℚ)) :
      HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ relativeFixedFieldEulerFactor v T s)
        (dedekindZeta (fixedField T) s) := by
    simp_rw [relativeFixedFieldEulerFactor_def]
    exact dedekindZeta_hasProd_relative (K := ℚ) (L := fixedField T) s hs
  have hleft := (hp ⊥).mul ((hp ⊤).pow 2)
  have hright := (hp A).mul ((hp H).pow 2)
  have heq := relativeFixedFieldEulerFactor_mul_sq_eq_of_fixedBy_add_twice_eq ⊥ ⊤ A H
    (s3_fixedBy_coset_relation e a)
  have h := hleft.congr_fun (fun v ↦ (heq v s).symm)
  have hf := h.unique hright
  rw [fixedField_bot, IsGalois.fixedField_top,
    congrFun (dedekindZeta_eq_of_algEquiv (IntermediateField.topEquiv (F := ℚ) (E := E))) s,
    congrFun (dedekindZeta_eq_of_algEquiv (IntermediateField.botEquiv (F := ℚ) (E := E))) s] at hf
  exact hf

/-- The continued zeta relation holds at every point away from the pole at one. -/
theorem dedekindZetaC_s3_relation (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3)
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC E s * dedekindZetaC ℚ s ^ 2 =
      dedekindZetaC (s3QuadraticField e) s * dedekindZetaC (s3CubicField e a) s ^ 2 := by
  let F := s3QuadraticField e
  let C := s3CubicField e a
  have hEq : EqOn (fun z ↦ dedekindZetaC E z * dedekindZetaC ℚ z ^ 2)
      (fun z ↦ dedekindZetaC F z * dedekindZetaC C z ^ 2) {z | 1 < z.re} := by
    intro z hz
    simpa only [dedekindZetaC_eq_dedekindZeta _ hz] using dedekindZeta_s3_relation e a z hz
  exact eq_of_meromorphic_of_eqOn_halfPlane
    ((meromorphic_dedekindZetaC E).mul ((meromorphic_dedekindZetaC ℚ).pow (n := 2)))
    ((meromorphic_dedekindZetaC F).mul ((meromorphic_dedekindZetaC C).pow (n := 2))) hEq
    ((analyticAt_dedekindZetaC E hs).fun_mul ((analyticAt_dedekindZetaC ℚ hs).fun_pow 2))
    ((analyticAt_dedekindZetaC F hs).fun_mul ((analyticAt_dedekindZetaC C hs).fun_pow 2))

private theorem tendsto_dedekindZetaC_real_atTop (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ ↦ dedekindZetaC K (t : ℂ)) atTop (𝓝 1) := by
  let c := normCoeff K (1 : IdealArithmeticFunction K)
  have hsum : LSeriesSummable c 2 := (LSeriesSummable_normCoeff_one_iff K).mpr (by norm_num)
  have hlim := LSeries.tendsto_atTop (hsum.abscissaOfAbsConv_le.trans_lt (by simp))
  have h₁ : c 1 = 1 := by simp [c, normCoeff_apply_one]
  rw [h₁] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht' : 1 < (t : ℂ).re := by simpa using ht
  rw [dedekindZetaC_eq_dedekindZeta K ht', dedekindZeta_eq_LSeries_normCoeff_one]

private theorem tendsto_heckeLFunctionC_real_atTop {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) (hη : HasHeckeContinuation η) :
    Tendsto (fun t : ℝ ↦ heckeLFunctionC η (t : ℂ)) atTop (𝓝 1) := by
  let c := normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction
  have hconv := summable_idealTerm_of_unitary_of_one_lt_re η.toUnitaryIdealWeight
    (show 1 < (2 : ℂ).re by norm_num)
  have hsum : LSeriesSummable c 2 := LSeriesSummable_normCoeff K hconv
  have hlim := LSeries.tendsto_atTop (hsum.abscissaOfAbsConv_le.trans_lt (by simp))
  have h₁ : c 1 = 1 := by
    simp [c, normCoeff_apply_one, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  rw [h₁] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  exact (heckeLFunctionC_eq_LSeries_of_hasHeckeContinuation η hη (by simpa using ht)).symm

/-- Two holomorphic square roots on a right half-plane agree if both tend to one along
the positive real ray. -/
private theorem eqOn_halfPlane_of_sq_eq {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | 1 < z.re}) (hg : AnalyticOnNhd ℂ g {z | 1 < z.re})
    (hsq : ∀ z : ℂ, 1 < z.re → f z ^ 2 = g z ^ 2)
    (hf_lim : Tendsto (fun t : ℝ ↦ f (t : ℂ)) atTop (𝓝 1))
    (hg_lim : Tendsto (fun t : ℝ ↦ g (t : ℂ)) atTop (𝓝 1)) :
    EqOn f g {z | 1 < z.re} := by
  have hsum := hf_lim.add hg_lim
  obtain ⟨t, ht, hne⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hsum.eventually_ne (show (1 : ℂ) + 1 ≠ 0 by norm_num))).exists
  have hz : (t : ℂ) ∈ {z : ℂ | 1 < z.re} := by simpa using ht
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 1).isPreconnected hz ?_
  filter_upwards [ho.mem_nhds hz, ((hf _ hz).fun_add (hg _ hz)).continuousAt.eventually_ne hne]
    with z hz hne
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_right hne
  calc
    (f z - g z) * (f z + g z) = f z ^ 2 - g z ^ 2 := by ring
    _ = 0 := sub_eq_zero.mpr (hsq z hz)

/-- The cubic field zeta function contains the same primitive Hecke factor as the
sextic field, with multiplicity one. -/
theorem dedekindZetaC_s3CubicField_eq_mul_cubicFactor
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3)
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    dedekindZetaC (s3CubicField e a) s =
      dedekindZetaC ℚ s * heckeLFunctionC (s3ArtinRayCharacter e ψ) s := by
  let F := s3QuadraticField e
  let C := s3CubicField e a
  let L := heckeLFunctionC (s3ArtinRayCharacter e ψ)
  have hL : AnalyticOnNhd ℂ L {z | 1 < z.re} := analyticOnNhd_heckeLFunctionC _
  have heq : EqOn (dedekindZetaC C) (fun z ↦ dedekindZetaC ℚ z * L z) {z | 1 < z.re} := by
    refine eqOn_halfPlane_of_sq_eq (analyticOnNhd_dedekindZetaC C)
      (fun z hz ↦ (analyticOnNhd_dedekindZetaC ℚ z hz).fun_mul (hL z hz)) ?_
      (tendsto_dedekindZetaC_real_atTop C) ?_
    · intro z hz
      have hz1 : z ≠ 1 := by rintro rfl; simp at hz
      have hE := dedekindZetaC_s3_eq_mul_cubicFactors_of_analyticAt e hz1
        (fun θ ↦ analyticOnNhd_heckeLFunctionC (s3ArtinRayCharacter e θ) z hz) hψ
      rw [heckeLFunctionC_s3_inv] at hE
      have hrel := dedekindZetaC_s3_relation e a hz1
      rw [hE] at hrel
      have hhalfPlane : IsOpen {w : ℂ | 1 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hn : ∀ᶠ w in 𝓝 z, dedekindZetaC F w ≠ 0 := by
        filter_upwards [hhalfPlane.mem_nhds hz] with w hw
        rw [dedekindZetaC_eq_dedekindZeta F hw]
        exact dedekindZeta_ne_zero_of_one_lt_re hw
      apply mul_left_cancel₀ (mem_of_mem_nhds hn)
      calc
        dedekindZetaC F z * dedekindZetaC C z ^ 2 =
            dedekindZetaC F z * L z * L z * dedekindZetaC ℚ z ^ 2 := hrel.symm
        _ = _ := by ring
    · simpa using (tendsto_dedekindZetaC_real_atTop ℚ).mul
        (tendsto_heckeLFunctionC_real_atTop _ (hasHeckeContinuation _))
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  exact eq_of_meromorphic_of_eqOn_halfPlane (meromorphic_dedekindZetaC C)
    ((meromorphic_dedekindZetaC ℚ).mul
      (meromorphicOn_univ.mp (meromorphicNFOn_heckeLFunctionC _).meromorphicOn)) heq
    (analyticAt_dedekindZetaC C hs)
    ((analyticAt_dedekindZetaC ℚ hs).fun_mul (analyticAt_heckeLFunctionC _ h₀ hs))

end ERH
