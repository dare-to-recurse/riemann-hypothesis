module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.RingTheory.Ideal.Int
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic

/-!
# Dedekind zeta Euler products with finitely many rational primes omitted

The Euler product grouped by rational primes gives a bridge from good-prime local
factor identities to a continued zeta identity with an explicit entire correction.
The correction is nonzero throughout the open right half-plane.
-/

public section

open Ideal IsDedekindDomain NumberField
open scoped BigOperators Topology NumberField

namespace ERH

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def primesOverRationalPrime (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    Finset (Ideal (𝓞 K)) :=
  primesOverFinset (span {(p.val : ℤ)}) (𝓞 K)

private theorem mem_primesOverRationalPrime {p : Nat.Primes} {P : Ideal (𝓞 K)} :
    P ∈ primesOverRationalPrime K p ↔ P ∈ (span {(p.val : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  exact mem_primesOverFinset_iff (by simpa using p.prop.ne_zero) (𝓞 K)

private noncomputable def rationalPrime (P : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  haveI : NeZero P.asIdeal := ⟨P.ne_bot⟩
  ⟨absNorm (P.asIdeal.under ℤ), Nat.absNorm_under_prime P.asIdeal⟩

private noncomputable def primeIdealSigmaEquiv (K : Type*) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, {P // P ∈ primesOverRationalPrime K p}) ≃ HeightOneSpectrum (𝓞 K) where
  toFun P :=
    have hP := mem_primesOverRationalPrime.mp P.2.property
    letI : P.2.val.LiesOver (span {(P.1.val : ℤ)}) := hP.2
    ⟨P.2.val, hP.1, Ideal.ne_bot_of_liesOver_of_ne_bot
      (p := span {(P.1.val : ℤ)}) (by simpa using P.1.prop.ne_zero) P.2.val⟩
  invFun P :=
    ⟨rationalPrime P, ⟨P.asIdeal, mem_primesOverRationalPrime.mpr ⟨P.isPrime, by
      change P.asIdeal.LiesOver (span {(absNorm (P.asIdeal.under ℤ) : ℤ)})
      infer_instance⟩⟩⟩
  left_inv := by
    rintro ⟨p, P⟩
    have h := (mem_primesOverRationalPrime.mp P.property).2.over
    refine Sigma.subtype_ext (Subtype.ext ?_) rfl
    change absNorm (P.val.under ℤ) = p.val
    rw [← h]
    simp
  right_inv _ := HeightOneSpectrum.ext rfl

/-- Regroup the absolutely convergent Dedekind zeta Euler product by rational prime. -/
theorem dedekindZeta_hasProd_rationalPrime {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∏ P ∈ primesOverFinset (span {(p.val : ℤ)}) (𝓞 K),
      (1 - (absNorm P : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  let localFactor : Ideal (𝓞 K) → ℂ := fun P ↦ (1 - (absNorm P : ℂ) ^ (-s))⁻¹
  have h := (primeIdealSigmaEquiv K).hasProd_iff.mpr
    (TauCeti.dedekindZeta_eulerProduct_hasProd (K := K) hs)
  exact HasProd.sigma h fun p ↦ (primesOverRationalPrime K p).hasProd localFactor

/-- The product of the Euler denominators at the primes dividing the level. -/
noncomputable def dedekindZetaLevelCorrection (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (s : ℂ) : ℂ :=
  ∏ p ∈ n.primeFactors, ∏ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
    (1 - (absNorm P : ℂ) ^ (-s))

private theorem one_lt_absNorm_of_mem_primesOverRationalPrime {p : Nat.Primes}
    {P : Ideal (𝓞 K)} (hP : P ∈ primesOverRationalPrime K p) : 1 < absNorm P := by
  have hOver := mem_primesOverRationalPrime.mp hP
  let : Fact p.val.Prime := ⟨p.prop⟩
  let : P.IsPrime := hOver.1
  let : P.LiesOver (span {(p.val : ℤ)}) := hOver.2
  simpa only [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal] using
    NumberField.HeightOneSpectrum.one_lt_absNorm (TauCeti.NumberField.heightOneSpectrumOfLiesOver p.val P)

private theorem one_sub_absNorm_cpow_ne_zero {p : Nat.Primes} {P : Ideal (𝓞 K)}
    (hP : P ∈ primesOverRationalPrime K p) {s : ℂ} (hs : 0 < s.re) :
    1 - (absNorm P : ℂ) ^ (-s) ≠ 0 := by
  have hN := one_lt_absNorm_of_mem_primesOverRationalPrime hP
  have hNorm : ‖(absNorm P : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hN.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN) (neg_neg_of_pos hs)
  intro heq
  simp [← eq_of_sub_eq_zero heq] at hNorm

/-- The correction is nonzero throughout the open right half-plane. -/
theorem dedekindZetaLevelCorrection_ne_zero (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    dedekindZetaLevelCorrection K n s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ Finset.prod_ne_zero_iff.mpr fun P hP ↦ ?_
  exact one_sub_absNorm_cpow_ne_zero (p := ⟨p, Nat.prime_of_mem_primeFactors hp⟩) hP hs

/-- Omitting the primes dividing a nonzero level multiplies the Euler product by those
primes' Euler denominators. -/
theorem dedekindZeta_hasProd_rationalPrime_away {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ if p.val ∣ n then 1 else
      ∏ P ∈ primesOverFinset (span {(p.val : ℤ)}) (𝓞 K),
        (1 - (absNorm P : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s * dedekindZetaLevelCorrection K n s) := by
  classical
  let localFactor (p : Nat.Primes) : ℂ :=
    ∏ P ∈ primesOverRationalPrime K p, (1 - (absNorm P : ℂ) ^ (-s))
  have localFactor_ne (p : Nat.Primes) : localFactor p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hP ↦ one_sub_absNorm_cpow_ne_zero hP (zero_lt_one.trans hs)
  let bad : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime
  have mem_bad (p : Nat.Primes) : p ∈ bad ↔ p.val ∣ n := by
    change (show {p // Nat.Prime p} from p) ∈ n.primeFactors.subtype Nat.Prime ↔ p.val ∣ n
    rw [Finset.mem_subtype, Nat.mem_primeFactors]
    simp [p.prop, hn]
  have hFinite : HasProd (fun p : Nat.Primes ↦ if p.val ∣ n then localFactor p else 1)
      (dedekindZetaLevelCorrection K n s) := by
    have hSupp (p : Nat.Primes) (hp : p ∉ bad) :
        (if p.val ∣ n then localFactor p else 1) = 1 := ite_eq_right (mt (mem_bad p).mpr hp)
    have hCorrection :
        (∏ p ∈ bad, (if p.val ∣ n then localFactor p else 1)) =
          dedekindZetaLevelCorrection K n s := by
      calc
        _ = ∏ p ∈ bad, localFactor p :=
          Finset.prod_congr rfl fun p hp ↦ ite_eq_left ((mem_bad p).mp hp)
        _ = _ := Finset.prod_subtype_of_mem (s := n.primeFactors) (p := Nat.Prime)
          (fun q : ℕ ↦ ∏ P ∈ primesOverFinset (span {(q : ℤ)}) (𝓞 K),
            (1 - (absNorm P : ℂ) ^ (-s))) (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq)
    rw [← hCorrection]
    exact hasProd_prod_of_ne_finset_one hSupp
  refine ((dedekindZeta_hasProd_rationalPrime (K := K) hs).mul hFinite).congr_fun fun p ↦ ?_
  change (if p.val ∣ n then 1 else
    ∏ P ∈ primesOverRationalPrime K p, (1 - (absNorm P : ℂ) ^ (-s))⁻¹) =
      (∏ P ∈ primesOverRationalPrime K p, (1 - (absNorm P : ℂ) ^ (-s))⁻¹) *
        (if p.val ∣ n then localFactor p else 1)
  have heq : (∏ P ∈ primesOverRationalPrime K p, (1 - (absNorm P : ℂ) ^ (-s))⁻¹) =
      (localFactor p)⁻¹ := Finset.prod_inv_distrib _
  simp only [heq]
  by_cases hp : p.val ∣ n
  · simpa [hp] using (inv_mul_cancel₀ (localFactor_ne p)).symm
  · simp [hp]

open TauCeti.LFunctions

/-- The finite level correction is entire. -/
theorem analyticAt_dedekindZetaLevelCorrection (n : ℕ) (s : ℂ) :
    AnalyticAt ℂ (dedekindZetaLevelCorrection K n) s := by
  refine Finset.analyticAt_fun_prod _ fun p hp ↦ Finset.analyticAt_fun_prod _ fun P hP ↦ ?_
  have hN := one_lt_absNorm_of_mem_primesOverRationalPrime
    (p := ⟨p, Nat.prime_of_mem_primeFactors hp⟩) hP
  refine analyticAt_const.sub (Differentiable.analyticAt ?_ s)
  exact differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast hN.pos.ne'))

/-- Local Euler-factor equality away from the level yields factorization on the half-plane
of absolute convergence, with the omitted factors carried by the level correction. -/
theorem dedekindZeta_mul_levelCorrection_eq_prod_LFunction_of_local
    {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (χ : ι → DirichletCharacter ℂ n) {s : ℂ}
    (hs : 1 < s.re)
    (hlocal : ∀ p : Nat.Primes, ¬ p.val ∣ n →
      (∏ P ∈ primesOverFinset (span {(p.val : ℤ)}) (𝓞 K), (1 - (absNorm P : ℂ) ^ (-s))) =
      ∏ i, (1 - χ i p.val * (p.val : ℂ) ^ (-s))) :
    dedekindZeta K s * dedekindZetaLevelCorrection K n s = ∏ i, (χ i).LFunction s := by
  have hdirichlet :
      HasProd (fun p : Nat.Primes ↦ ∏ i, (1 - χ i p.val * (p.val : ℂ) ^ (-s))⁻¹)
        (∏ i, (χ i).LFunction s) := by
    refine hasProd_prod fun i _ ↦ ?_
    rw [(χ i).LFunction_eq_LSeries hs]
    exact (χ i).LSeries_eulerProduct_hasProd hs
  refine (dedekindZeta_hasProd_rationalPrime_away (K := K) (NeZero.ne n) hs).unique
    (hdirichlet.congr_fun fun p ↦ ?_)
  by_cases hp : p.val ∣ n
  · have hχ (i : ι) : χ i p.val = 0 :=
      (χ i).map_nonunit (mt (ZMod.isUnit_prime_iff_not_dvd p.prop).mp (not_not_intro hp))
    simp [hp, hχ]
  · rw [ite_eq_right hp]
    simpa only [← Finset.prod_inv_distrib] using congrArg (fun w : ℂ ↦ w⁻¹) (hlocal p hp)

/-- Local Euler-factor equality away from the level extends to the continued Dedekind zeta
throughout the right half-plane away from 1. -/
theorem dedekindZetaC_mul_levelCorrection_eq_prod_LFunction_of_local
    {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (χ : ι → DirichletCharacter ℂ n)
    (hlocal : ∀ (s : ℂ), 1 < s.re → ∀ p : Nat.Primes, ¬ p.val ∣ n →
      (∏ P ∈ primesOverFinset (span {(p.val : ℤ)}) (𝓞 K), (1 - (absNorm P : ℂ) ^ (-s))) =
      ∏ i, (1 - χ i p.val * (p.val : ℂ) ^ (-s)))
    {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    dedekindZetaC K s * dedekindZetaLevelCorrection K n s = ∏ i, (χ i).LFunction s := by
  let F (z : ℂ) := ∏ i, (χ i).LFunction z
  have hF : Meromorphic F := fun z ↦ MeromorphicAt.fun_prod fun i _ ↦ (χ i).meromorphic_LFunction z
  have hFan {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ F z :=
    Finset.analyticAt_fun_prod _ fun i _ ↦ (χ i).analyticAt_LFunction (Or.inl hz)
  have hGan {z : ℂ} (hz : 0 < z.re) (hz₁ : z ≠ 1) :
      AnalyticAt ℂ (fun t ↦ F t / dedekindZetaLevelCorrection K n t) z :=
    (hFan hz₁).div (analyticAt_dedekindZetaLevelCorrection n z)
      (dedekindZetaLevelCorrection_ne_zero n hz)
  have hG : Meromorphic (fun t ↦ F t / dedekindZetaLevelCorrection K n t) :=
    hF.div fun z ↦ (analyticAt_dedekindZetaLevelCorrection n z).meromorphicAt
  have hquot : dedekindZetaC K s = F s / dedekindZetaLevelCorrection K n s := by
    rw [dedekindZetaC_def]
    exact TauCeti.meromorphicContinuation_apply (σ := 1) hG
      (fun z hz ↦ by
        change 1 < z.re at hz
        exact hGan (zero_lt_one.trans hz) (fun h ↦ by subst z; simp at hz))
      (fun z hz ↦ (div_eq_iff (dedekindZetaLevelCorrection_ne_zero n (zero_lt_one.trans hz))).mpr
        (dedekindZeta_mul_levelCorrection_eq_prod_LFunction_of_local χ hz (hlocal z hz)).symm)
      (hGan hs hs₁)
  rw [hquot]
  exact div_mul_cancel₀ _ (dedekindZetaLevelCorrection_ne_zero n hs)
end ERH
