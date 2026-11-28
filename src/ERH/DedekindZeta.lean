module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Comparisons for the continued Dedekind zeta function

Tau Ceti supplies `dedekindZetaC_eq_dedekindZeta`, `analyticAt_dedekindZetaC_iff`,
`meromorphicOrderAt_dedekindZetaC_one`, and `meromorphicOrderAt_dedekindZetaC_ne_top`.
Together these identify the continuation on the initial half-plane, locate its simple pole,
and exclude a zero meromorphic germ at every point.
-/

public section

open TauCeti.LFunctions
open scoped NumberField nonZeroDivisors

namespace ERH

/-- On its half-plane of absolute convergence, the continued Dedekind zeta agrees with the
series over nonzero integral ideals. -/
theorem dedekindZetaC_eq_tsum_ideal (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    dedekindZetaC K s = ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  rw [dedekindZetaC_eq_dedekindZeta K hs, TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
    TauCeti.LSeries_normCoeff K (TauCeti.summable_idealTerm_one_iff.mpr hs)]
  exact tsum_congr (fun I ↦ by simp [TauCeti.idealTerm_def, Complex.cpow_neg, one_div])

/-- In the critical strip, the reciprocal completion factor is nonzero, so the continued
Dedekind zeta function and its completion have the same pointwise zeros. -/
theorem dedekindZetaC_eq_zero_iff_completed (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    dedekindZetaC K s = 0 ↔ completedDedekindZeta K s = 0 := by
  have h₀ : s ≠ 0 := by
    rintro rfl
    simp at hs₀
  have h₁ : s ≠ 1 := by
    rintro rfl
    simp at hs₁
  have hfactor : invDedekindZetaCompletionFactor K s ≠ 0 :=
    left_ne_zero_of_mul (by rw [invDedekindZetaCompletionFactor_mul_eq_one K hs₀]; exact one_ne_zero)
  rw [dedekindZetaC_eq_mul_completedDedekindZeta K h₀ h₁,
    ← invDedekindZetaCompletionFactor_def, mul_eq_zero, or_iff_right hfactor]

/-- The meromorphic normal form assigns the value zero at the simple pole at `1`.
Its meromorphic order there is `-1`. -/
theorem dedekindZetaC_one_eq_zero (K : Type*) [Field K] [NumberField K] :
    dedekindZetaC K 1 = 0 := by
  have hNF := meromorphicNFOn_dedekindZetaC K (Set.mem_univ (1 : ℂ))
  rcases meromorphicNFAt_iff_analyticAt_or.mp hNF with h | h
  · exact False.elim ((analyticAt_dedekindZetaC_iff K).mp h rfl)
  · exact h.2.2

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- A rational algebra isomorphism preserves the norm counts of integral ideals and hence
the defining Dedekind zeta series. -/
theorem dedekindZeta_eq_of_algEquiv (e : K ≃ₐ[ℚ] L) :
    NumberField.dedekindZeta K = NumberField.dedekindZeta L := by
  let eInt : 𝓞 K ≃+* 𝓞 L := (e.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  have hcard (n : ℕ) :
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
        Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} := by
    refine Nat.card_congr (eInt.idealComapOrderIso.symm.toEquiv.subtypeEquiv fun I ↦ ?_)
    change Ideal.absNorm I = n ↔ Ideal.absNorm (I.map eInt) = n
    rw [Ideal.absNorm_map_of_ringEquiv]
  funext s
  simp [NumberField.dedekindZeta, hcard]

/-- Rationally isomorphic models have equal continued Dedekind zeta functions by uniqueness
from the half-plane of convergence. -/
theorem dedekindZetaC_eq_of_algEquiv (e : K ≃ₐ[ℚ] L) : dedekindZetaC K = dedekindZetaC L := by
  rw [dedekindZetaC_def, dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_congr fun s _ ↦ congrFun (dedekindZeta_eq_of_algEquiv e) s

end ERH
