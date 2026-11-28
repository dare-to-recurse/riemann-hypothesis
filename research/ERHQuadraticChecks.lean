import ERH.Main
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-! Concrete quadratic models for issue #7. Run
`lake env lean research/ERHQuadraticChecks.lean` in the verification unit after building
`ERH.Main`. -/

open Module NumberField TauCeti.Multiquadratic

namespace ERH

/-- For a prime absolute discriminant, check the conductor and the unique ramified prime. -/
private theorem quadratic_prime_discr_checks {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (hD : (discr K).natAbs = p) :
    let χ := fundamentalDiscriminantCharCast ℂ (discr K) (isFundamentalDiscr_discr hK)
    ExtendedRiemannHypothesis K ∧ χ.conductor = p ∧ ramifiedPrimes K = {p} ∧ χ p = 0 := by
  have hram (q : ℕ) (hq : q.Prime) : q ∈ ramifiedPrimes K ↔ q = p := by
    rw [mem_ramifiedPrimes_iff_dvd_discr hq, ← Int.natAbs_dvd_natAbs,
      Int.natAbs_natCast, hD, Nat.prime_dvd_prime_iff_eq hq hp]
  have hramSet : ramifiedPrimes K = {p} := by
    ext q
    constructor
    · intro hq
      exact (hram q (mem_ramifiedPrimes_iff.mp hq).1).mp hq
    · rintro (rfl : q = p)
      exact (hram _ hp).mpr rfl
  refine ⟨extendedRiemannHypothesis_quadratic K hK, ?_, hramSet, ?_⟩
  · rw [conductor_fundamentalDiscriminantCharCast, hD]
  · have : Fact p.Prime := ⟨hp⟩
    rw [fundamentalDiscriminantCharCast_apply, Int.cast_eq_zero]
    exact (fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mpr ((hram p hp).mpr rfl)

section Examples

local instance : Fact (¬ IsSquare (5 : ℤ)) :=
  ⟨(Nat.prime_iff_prime_int.mp Nat.prime_five).not_isSquare⟩

local instance : Fact (¬ IsSquare (-3 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

private abbrev SqrtFive := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
private abbrev SqrtNegThree := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0

example :
    let χ := fundamentalDiscriminantCharCast ℂ (discr SqrtFive)
      (isFundamentalDiscr_discr (QuadraticAlgebra.finrank_eq_two _ _))
    IsTotallyReal SqrtFive ∧ ExtendedRiemannHypothesis SqrtFive ∧
      χ.conductor = 5 ∧ ramifiedPrimes SqrtFive = {5} ∧ χ 5 = 0 := by
  have hD : discr SqrtFive = 5 :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := 5)
      (Nat.prime_iff_prime_int.mp Nat.prime_five).squarefree (by norm_num)
  have hK : finrank ℚ SqrtFive = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hReal : IsTotallyReal SqrtFive :=
    IsTotallyReal.of_zero_lt_discr (by norm_num [hD]) (by norm_num [hK])
  exact ⟨hReal, quadratic_prime_discr_checks hK Nat.prime_five (by norm_num [hD])⟩

example :
    let χ := fundamentalDiscriminantCharCast ℂ (discr SqrtNegThree)
      (isFundamentalDiscr_discr (QuadraticAlgebra.finrank_eq_two _ _))
    IsTotallyComplex SqrtNegThree ∧ ExtendedRiemannHypothesis SqrtNegThree ∧
      χ.conductor = 3 ∧ ramifiedPrimes SqrtNegThree = {3} ∧ χ 3 = 0 := by
  have hD : discr SqrtNegThree = -3 :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -3)
      (Nat.prime_iff_prime_int.mp Nat.prime_three).neg.squarefree (by norm_num)
  have hK : finrank ℚ SqrtNegThree = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hComplex : IsTotallyComplex SqrtNegThree :=
    IsTotallyComplex.of_discr_lt_zero (by norm_num [hD]) hK
  exact ⟨hComplex, quadratic_prime_discr_checks hK Nat.prime_three (by norm_num [hD])⟩

end Examples

end ERH
