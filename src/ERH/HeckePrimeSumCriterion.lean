module

public import ERH.RayHeckeContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.NumberTheory.LSeries.SumCoeff

/-! # A two-sided prime-sum criterion for zero-freeness of a Hecke L-function -/

public section

open Filter Finset MeasureTheory NumberField Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Asymptotics Topology

namespace ERH

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Power-saving cancellation in the norm-regrouped twisted von Mangoldt sum excludes zeros
and poles of the continued Hecke function to the right of the bound's exponent. -/
theorem heckeLFunctionC_ne_zero_of_vonMangoldtSum_isBigO (η : RayClassCharacter 𝔪)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n,
      normCoeff K η.toMultiplicativeIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform k)
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ β)
    {s : ℂ} (hs : β < s.re) : heckeLFunctionC η s ≠ 0 := by
  let χ := η.toMultiplicativeIdealWeight
  let f := normCoeff K χ.toIdealArithmeticFunction.vonMangoldtTransform
  let H : ℂ → ℂ := fun z ↦ z * ∫ t in Ioi (1 : ℝ),
    (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(z + 1))
  let L := heckeLFunctionC η
  let U : Set ℂ := {z | β < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hH : AnalyticOnNhd ℂ H U :=
    (LSeries.differentiableOn_mul_integral_of_isBigO f hbound).analyticOnNhd hU
  have hL : MeromorphicOn L univ := (meromorphicNFOn_heckeLFunctionC η).meromorphicOn
  have hLS : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re} := by
    intro z hz
    have heq := heckeLFunctionC_eq_LSeries_of_hasHeckeContinuation η (hasHeckeContinuation η) hz
    simpa only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      RayClassCharacter.val_toUnitaryIdealWeight] using heq
  have hhalf : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq (z : ℂ) (hz : 1 < z.re) : -logDeriv L z = H z := by
    have habs : idealAbscissaOfAbsConv K χ.toIdealArithmeticFunction < z.re :=
      idealAbscissaOfAbsConv_lt_re_of_bounded (f := χ.toIdealArithmeticFunction)
        (fun I ↦ by simpa using η.toUnitaryIdealWeight.norm_le_one I) hz
    have hseries := χ.LSeriesHasSum_normCoeff_vonMangoldtTransform habs
    dsimp only [H]
    rw [← LSeries_eq_mul_integral f hβ₀ (hβ₁.trans hz) hseries.LSeriesSummable hbound,
      hseries.LSeries_eq]
    have hev : L =ᶠ[𝓝 z] LSeries (normCoeff K χ.toIdealArithmeticFunction) :=
      eventually_of_mem (hhalf.mem_nhds hz) fun _ hw ↦ hLS hw
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have h₂ : 1 < (2 : ℂ).re := by norm_num
  have h₂U : (2 : ℂ) ∈ U := hβ₁.trans h₂
  have heq₂ : (fun z ↦ -logDeriv L z) =ᶠ[𝓝 (2 : ℂ)] H := by
    filter_upwards [hhalf.mem_nhds h₂] with z hz using heq z hz
  have hlog : MeromorphicOn (fun z ↦ -logDeriv L z) U :=
    fun z _ ↦ (hL z (mem_univ z)).logDeriv.neg
  have hev := hlog.eventuallyEq_of_isPreconnected hH.meromorphicOn
    (convex_halfSpace_re_gt β).isPreconnected h₂U hs
    (heq₂.filter_mono nhdsWithin_le_nhds)
  have hnonneg := (hH s hs).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr hev] at hnonneg
  change 0 ≤ meromorphicOrderAt (-logDeriv L) s at hnonneg
  rw [← meromorphicOrderAt_neg (f := logDeriv L)] at hnonneg
  have hne₂ : L 2 ≠ 0 := by
    rw [hLS h₂]
    have hsum := summable_idealTerm_of_unitary_of_one_lt_re η.toUnitaryIdealWeight h₂
    simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      RayClassCharacter.val_toUnitaryIdealWeight] at hsum
    exact χ.LSeries_ne_zero_of_summable_idealTerm hsum
  have hNF₂ := meromorphicNFOn_heckeLFunctionC η (mem_univ (2 : ℂ))
  have h₂order := hNF₂.meromorphicOrderAt_eq_zero_iff.mpr hne₂
  have htop := hL.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 2) (mem_univ s) (by rw [h₂order]; simp)
  have hsOrder : meromorphicOrderAt L s = 0 := by
    by_contra hn
    rw [meromorphicOrderAt_logDeriv_eq_neg_one hn htop] at hnonneg
    exact (not_le_of_gt (show (-1 : WithTop ℤ) < 0 by decide)) hnonneg
  exact ((meromorphicNFOn_heckeLFunctionC η (mem_univ s)).meromorphicOrderAt_eq_zero_iff).mp hsOrder

end ERH
