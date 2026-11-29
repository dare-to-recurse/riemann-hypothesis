import ERH.CyclicLayer
import ERH.SymmetricThreeCharacters
import ERH.SymmetricThreeFields
import ERH.SymmetricThreeReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Field
import TauCeti.NumberTheory.Chebotarev.FixedField.S3Contraction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower

/-! The cubic root field and its quadratic resolvent for `X³ − 2`. -/

noncomputable section

open Polynomial Equiv Equiv.Perm IntermediateField MulAction TauCeti
open Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open TauCeti.GlobalNumberFields
open TauCeti.LFunctions
open scoped NumberField

namespace ERH

private abbrev cubeTwo : ℚ[X] := X ^ 3 - 2
private abbrev CubeTwoSplittingField := cubeTwo.SplittingField

private instance : Fact ((cubeTwo.map (algebraMap ℚ CubeTwoSplittingField)).Splits) :=
  ⟨SplittingField.splits cubeTwo⟩

private instance : IsGalois ℚ CubeTwoSplittingField :=
  IsGalois.of_separable_splitting_field irreducible_X_pow_three_sub_two.separable

private theorem cubeTwo_degree : cubeTwo.natDegree = 3 :=
  hasGaloisLabel_X_pow_three_sub_two.natDegree_eq

private def cubeTwoRootNumbering : cubeTwo.rootSet CubeTwoSplittingField ≃ Fin 3 :=
  Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree irreducible_X_pow_three_sub_two.separable
      (SplittingField.splits cubeTwo)).trans cubeTwo_degree)

private def cubeTwoPermutation : Gal(CubeTwoSplittingField/ℚ) →* Equiv.Perm (Fin 3) :=
  cubeTwoRootNumbering.permCongrHom.toMonoidHom.comp
    ((Gal.galActionHom cubeTwo CubeTwoSplittingField).comp (Gal.restrict cubeTwo CubeTwoSplittingField))

private def cubeTwoGaloisEquiv : Gal(CubeTwoSplittingField/ℚ) ≃* Equiv.Perm (Fin 3) := by
  have hRest : Function.Injective (Gal.restrict cubeTwo CubeTwoSplittingField) :=
    Finite.injective_iff_surjective.mpr (Gal.restrict_surjective cubeTwo CubeTwoSplittingField)
  have hInj : Function.Injective cubeTwoPermutation :=
    cubeTwoRootNumbering.permCongrHom.injective.comp
      ((Gal.galActionHom_injective cubeTwo CubeTwoSplittingField).comp hRest)
  apply MulEquiv.ofBijective cubeTwoPermutation
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨hInj, ?_⟩
  change Nat.card cubeTwo.Gal = _
  rw [natCard_gal_X_pow_three_sub_two, Nat.card_perm, Nat.card_fin]
  decide

private theorem cubeTwoGaloisEquiv_apply (σ : Gal(CubeTwoSplittingField/ℚ)) :
    cubeTwoGaloisEquiv σ = cubeTwoRootNumbering.permCongr
      (Gal.galActionHom cubeTwo CubeTwoSplittingField (Gal.restrict cubeTwo CubeTwoSplittingField σ)) :=
  rfl

example : Module.finrank ℚ CubeTwoSplittingField = 6 :=
  finrank_s3 cubeTwoGaloisEquiv

example : Module.finrank ℚ (s3QuadraticField cubeTwoGaloisEquiv) = 2 :=
  finrank_s3QuadraticField cubeTwoGaloisEquiv

example (a : Fin 3) : Module.finrank ℚ (s3CubicField cubeTwoGaloisEquiv a) = 3 :=
  finrank_s3CubicField cubeTwoGaloisEquiv a

private theorem cubeTwoQuadraticField_eq_discrField :
    s3QuadraticField cubeTwoGaloisEquiv = discrField cubeTwo CubeTwoSplittingField := by
  classical
  rw [← fixedField_evenAutSubgroup irreducible_X_pow_three_sub_two.separable (by simp)]
  change fixedField ((alternatingGroup (Fin 3)).comap cubeTwoGaloisEquiv.toMonoidHom) = _
  apply congrArg fixedField
  ext σ
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, cubeTwoGaloisEquiv_apply, mem_alternatingGroup, sign_permCongr]
  rfl

private theorem cubeTwoCubicField_eq_rootField (a : Fin 3) :
    s3CubicField cubeTwoGaloisEquiv a =
      ℚ⟮(cubeTwoRootNumbering.symm a : CubeTwoSplittingField)⟯ := by
  rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮(cubeTwoRootNumbering.symm a : CubeTwoSplittingField)⟯]
  change fixedField ((stabilizer (Equiv.Perm (Fin 3)) a).comap cubeTwoGaloisEquiv.toMonoidHom) = _
  apply congrArg fixedField
  ext σ
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, cubeTwoGaloisEquiv_apply, mem_stabilizer_iff,
    fixingSubgroup_adjoin_simple, mem_stabilizer_iff]
  change cubeTwoRootNumbering (Gal.galActionHom cubeTwo CubeTwoSplittingField
    (Gal.restrict cubeTwo CubeTwoSplittingField σ) (cubeTwoRootNumbering.symm a)) = a ↔ _
  rw [← cubeTwoRootNumbering.apply_symm_apply a, cubeTwoRootNumbering.injective.eq_iff,
    Subtype.ext_iff, Gal.galActionHom_restrict]
  simp only [Equiv.symm_apply_apply, AlgEquiv.smul_def]

/-- The quadratic resolvent is the splitting field of `X² + 3` over ℚ. -/
private theorem cubeTwoQuadraticField_sqrt_neg_three :
    Nonempty ((X ^ 2 - C (-3) : ℚ[X]).SplittingField ≃ₐ[ℚ]
      s3QuadraticField cubeTwoGaloisEquiv) := by
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin (p := cubeTwo)
    irreducible_X_pow_three_sub_two.separable (SplittingField.splits cubeTwo)
  let d := discrSqrt e.symm
  have hd : d ^ 2 = algebraMap ℚ CubeTwoSplittingField cubeTwo.discr :=
    (show cubeTwo.Monic by
      change (X ^ 3 - C (2 : ℚ)).Monic
      exact monic_X_pow_sub_C _ (by decide)).discrSqrt_sq e.symm
  let t := d / 6
  have ht : t ^ 2 = algebraMap ℚ CubeTwoSplittingField (-3) := by
    dsimp only [t]
    rw [div_pow, hd, discr_X_pow_three_sub_two]
    push_cast
    norm_num
  have hF : discrField cubeTwo CubeTwoSplittingField = ℚ⟮t⟯ := by
    rw [discrField_eq_adjoin_simple hd]
    apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      have hmem : t ∈ ℚ⟮t⟯ := mem_adjoin_simple_self ℚ t
      have hmul : t * 6 ∈ ℚ⟮t⟯ := (ℚ⟮t⟯).mul_mem hmem (by norm_num)
      have hEq : t * 6 = d := div_mul_cancel₀ d (by norm_num)
      rwa [hEq] at hmul
    · exact adjoin_simple_le_iff.mpr
        ((ℚ⟮d⟯).div_mem (mem_adjoin_simple_self ℚ d) (by norm_num))
  let g : ℚ[X] := X ^ 2 - C (-3)
  have hg : IsSplittingField ℚ (↥ℚ⟮t⟯) g := by
    rw [← adjoin_rootSet_X_pow_two_sub_C ht]
    exact adjoin_rootSet_isSplittingField (Polynomial.splits_map_X_pow_two_sub_C ht)
  rw [cubeTwoQuadraticField_eq_discrField, hF]
  exact ⟨(IsSplittingField.algEquiv _ g).symm⟩

example (a : Fin 3) : ¬ IsGalois ℚ (s3CubicField cubeTwoGaloisEquiv a) :=
  s3CubicField_not_isGalois cubeTwoGaloisEquiv a

example : IsCyclic Gal(CubeTwoSplittingField/(s3QuadraticField cubeTwoGaloisEquiv)) :=
  isCyclic_over_s3QuadraticField cubeTwoGaloisEquiv

section NumberFields

variable {K : Type*} [Field K] [NumberField K] (Q : HeightOneSpectrum (𝓞 K))

omit [NumberField K] in
private theorem mem_prime_over_nat (p : ℕ) [Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (p : 𝓞 K) ∈ Q.asIdeal := by
  rw [← map_natCast (algebraMap ℤ (𝓞 K)), ← Ideal.mem_comap, ← Ideal.under_def,
    ← Q.asIdeal.over_def (Ideal.span {(p : ℤ)})]
  exact Ideal.subset_span (by simp)

/-- A power that is the rational prime times a factor prime to the prime above
it gives a divisor of the ramification index. -/
private theorem dvd_ramificationIdx_of_pow (p : ℕ) (hp : p ≠ 0)
    [Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (n : ℕ) (a b : 𝓞 K)
    (hab : a ^ n = (p : 𝓞 K) * b) (hb : b ∉ Q.asIdeal) :
    n ∣ Q.asIdeal.ramificationIdx ℤ := by
  classical
  have hp' : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simpa using hp
  have hb' : Ideal.span {b} ≠ ⊥ := by
    simpa using (show b ≠ 0 from fun h ↦ hb (h.symm ▸ Q.asIdeal.zero_mem))
  have hcount : (normalizedFactors (Ideal.span {b})).count Q.asIdeal = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hmem
    have hdvd := dvd_of_mem_normalizedFactors hmem
    exact hb ((Ideal.le_of_dvd hdvd) (Ideal.subset_span (by simp)))
  have hspan := congrArg (fun z : 𝓞 K ↦ Ideal.span {z}) hab
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton] at hspan
  have hc := congrArg (fun I : Ideal (𝓞 K) ↦ (normalizedFactors I).count Q.asIdeal) hspan
  rw [normalizedFactors_pow, normalizedFactors_mul hp' hb', Multiset.count_add, hcount,
    add_zero, Multiset.count_nsmul] at hc
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) =
      Ideal.span {(p : 𝓞 K)} := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span {(p : ℤ)}) Q.asIdeal (hmap.symm ▸ hp'), hmap, ← hc]
  exact dvd_mul_right _ _

private theorem cubeTwo_three_dvd_ramificationIdx_two (a : 𝓞 K) (ha : a ^ 3 = 2)
    [Q.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    3 ∣ Q.asIdeal.ramificationIdx ℤ :=
  dvd_ramificationIdx_of_pow Q 2 (by decide) 3 a 1 (by simpa using ha) Q.isPrime.one_notMem

private theorem cubeTwo_three_dvd_ramificationIdx_three (a : 𝓞 K) (ha : a ^ 3 = 2)
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    3 ∣ Q.asIdeal.ramificationIdx ℤ := by
  have hpow : (a + 1) ^ 3 = 3 * (a ^ 2 + a + 1) := by linear_combination ha
  have hmem : (a + 1) ^ 3 ∈ Q.asIdeal := hpow ▸ Q.asIdeal.mul_mem_right _ (mem_prime_over_nat Q 3)
  have ha1 : a + 1 ∈ Q.asIdeal := Q.isPrime.mem_of_pow_mem 3 hmem
  have hb : a ^ 2 + a + 1 ∉ Q.asIdeal := by
    intro hb
    have hm : a ^ 2 + a ∈ Q.asIdeal := by
      rw [show a ^ 2 + a = a * (a + 1) by ring]
      exact Q.asIdeal.mul_mem_left _ ha1
    have h1 : (1 : 𝓞 K) ∈ Q.asIdeal := by
      simpa using Q.asIdeal.sub_mem hb hm
    exact Q.isPrime.one_notMem h1
  exact dvd_ramificationIdx_of_pow Q 3 (by decide) 3 (a + 1) (a ^ 2 + a + 1) hpow hb

private theorem zetaThree_two_dvd_ramificationIdx_three (z : 𝓞 K) (hz : z ^ 2 + z + 1 = 0)
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    2 ∣ Q.asIdeal.ramificationIdx ℤ := by
  have hpow : (z - 1) ^ 2 = 3 * (-z) := by linear_combination hz
  have hb : -z ∉ Q.asIdeal := by
    intro hb
    have hzmem : z ∈ Q.asIdeal := by simpa using hb
    have hm : z ^ 2 + z ∈ Q.asIdeal := Q.asIdeal.add_mem
      (Q.asIdeal.pow_mem_of_mem hzmem 2 (by decide)) hzmem
    have h1 : (1 : 𝓞 K) ∈ Q.asIdeal := by
      simpa only [add_sub_cancel_left] using Q.asIdeal.sub_mem
        (show z ^ 2 + z + 1 ∈ Q.asIdeal by simp [hz]) hm
    exact Q.isPrime.one_notMem h1
  exact dvd_ramificationIdx_of_pow Q 3 (by decide) 2 (z - 1) (-z) hpow hb

private theorem zetaThree_inertiaDeg_ne_one_two (z : 𝓞 K) (hz : z ^ 2 + z + 1 = 0)
    [Q.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    Q.asIdeal.inertiaDeg ℤ ≠ 1 := by
  intro hf
  let A := 𝓞 K ⧸ Q.asIdeal
  let π : 𝓞 K →+* A := Ideal.Quotient.mk Q.asIdeal
  have hcard : Nat.card A = 2 := by
    change Nat.card (𝓞 K ⧸ Q.asIdeal) = 2
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_pow_inertiaDeg (Ideal.span {(2 : ℤ)}) Q.asIdeal,
      hf, pow_one, Ideal.absNorm_span_singleton, Algebra.norm_self]
    decide
  have hn : (2 : A) = 0 := by
    rw [← map_ofNat π 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_prime_over_nat Q 2)
  have hzπ : (π z) ^ 2 + π z + 1 = 0 := by simpa using congrArg π hz
  have hz0 : π z ≠ 0 := by
    intro h
    simp [h] at hzπ
  have hz1 : π z ≠ 1 := by
    intro h
    rw [h, one_pow, one_add_one_eq_two, hn, zero_add] at hzπ
    exact one_ne_zero hzπ
  obtain ⟨y, hy, hyuniq⟩ := (Nat.card_eq_two_iff' (0 : A)).mp hcard
  exact hz1 ((hyuniq (π z) hz0).trans (hyuniq 1 one_ne_zero).symm)

/-- Given integral cube and cube-unity roots, the degree-six splitting field has
ramification index three and residue degree two at every prime above two. -/
private theorem cubeTwo_rank_six_local_degree_two (hK : Module.finrank ℚ K = 6)
    (a z : 𝓞 K) (ha : a ^ 3 = 2) (hz : z ^ 2 + z + 1 = 0)
    [Q.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 3 ∧ Q.asIdeal.inertiaDeg ℤ = 2 := by
  have hdiv := cubeTwo_three_dvd_ramificationIdx_two Q a ha
  have hepos := Q.asIdeal.ramificationIdx_pos ℤ
  have hfpos := Q.asIdeal.inertiaDeg_pos ℤ
  have hf1 := zetaThree_inertiaDeg_ne_one_two Q z hz
  have hle := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank ℤ Q.asIdeal
  rw [RingOfIntegers.rank, hK] at hle
  have he3 : 3 ≤ Q.asIdeal.ramificationIdx ℤ := Nat.le_of_dvd hepos hdiv
  have hf2 : 2 ≤ Q.asIdeal.inertiaDeg ℤ := by omega
  constructor <;> nlinarith

/-- The degree-six splitting field is totally ramified at every prime above three. -/
private theorem cubeTwo_rank_six_local_degree_three (hK : Module.finrank ℚ K = 6)
    (a z : 𝓞 K) (ha : a ^ 3 = 2) (hz : z ^ 2 + z + 1 = 0)
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 6 ∧ Q.asIdeal.inertiaDeg ℤ = 1 := by
  have hdiv3 := cubeTwo_three_dvd_ramificationIdx_three Q a ha
  have hdiv2 := zetaThree_two_dvd_ramificationIdx_three Q z hz
  have hdiv6 : 6 ∣ Q.asIdeal.ramificationIdx ℤ :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hdiv2 hdiv3
  have hepos := Q.asIdeal.ramificationIdx_pos ℤ
  have hfpos := Q.asIdeal.inertiaDeg_pos ℤ
  have hle := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank ℤ Q.asIdeal
  rw [RingOfIntegers.rank, hK] at hle
  have he6 : 6 ≤ Q.asIdeal.ramificationIdx ℤ := Nat.le_of_dvd hepos hdiv6
  constructor <;> nlinarith

/-- A cubic root field is totally ramified at both rational primes two and three. -/
private theorem cubeTwo_rank_three_local_degrees (hK : Module.finrank ℚ K = 3)
    (a : 𝓞 K) (ha : a ^ 3 = 2) {p : ℕ} (hp : p = 2 ∨ p = 3)
    [Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 3 ∧ Q.asIdeal.inertiaDeg ℤ = 1 := by
  have hdiv : 3 ∣ Q.asIdeal.ramificationIdx ℤ := by
    rcases hp with rfl | rfl
    · exact cubeTwo_three_dvd_ramificationIdx_two Q a ha
    · exact cubeTwo_three_dvd_ramificationIdx_three Q a ha
  have hepos := Q.asIdeal.ramificationIdx_pos ℤ
  have hfpos := Q.asIdeal.inertiaDeg_pos ℤ
  have hle := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank ℤ Q.asIdeal
  rw [RingOfIntegers.rank, hK] at hle
  have he3 : 3 ≤ Q.asIdeal.ramificationIdx ℤ := Nat.le_of_dvd hepos hdiv
  constructor <;> nlinarith

/-- The quadratic resolvent is inert at two. -/
private theorem cubeTwo_rank_two_local_degree_two (hK : Module.finrank ℚ K = 2)
    (z : 𝓞 K) (hz : z ^ 2 + z + 1 = 0)
    [Q.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 1 ∧ Q.asIdeal.inertiaDeg ℤ = 2 := by
  have hepos := Q.asIdeal.ramificationIdx_pos ℤ
  have hfpos := Q.asIdeal.inertiaDeg_pos ℤ
  have hf1 := zetaThree_inertiaDeg_ne_one_two Q z hz
  have hle := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank ℤ Q.asIdeal
  rw [RingOfIntegers.rank, hK] at hle
  have hf2 : 2 ≤ Q.asIdeal.inertiaDeg ℤ := by omega
  constructor <;> nlinarith

/-- The quadratic resolvent is totally ramified at three. -/
private theorem cubeTwo_rank_two_local_degree_three (hK : Module.finrank ℚ K = 2)
    (z : 𝓞 K) (hz : z ^ 2 + z + 1 = 0)
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 2 ∧ Q.asIdeal.inertiaDeg ℤ = 1 := by
  have hdiv := zetaThree_two_dvd_ramificationIdx_three Q z hz
  have hepos := Q.asIdeal.ramificationIdx_pos ℤ
  have hfpos := Q.asIdeal.inertiaDeg_pos ℤ
  have hle := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank ℤ Q.asIdeal
  rw [RingOfIntegers.rank, hK] at hle
  have he2 : 2 ≤ Q.asIdeal.ramificationIdx ℤ := Nat.le_of_dvd hepos hdiv
  constructor <;> nlinarith

end NumberFields

private theorem integral_cubeRoot_of_pow_three_eq_two {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ^ 3 = 2) : ∃ a : 𝓞 K, a ^ 3 = 2 := by
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 3 - 2, by monicity; norm_num, ?_⟩
    rw [← aeval_def]
    simp [hx, map_ofNat]
  exact ⟨⟨x, hi⟩, Subtype.ext hx⟩

private theorem cubeTwo_root_pow (a : Fin 3) :
    (cubeTwoRootNumbering.symm a : CubeTwoSplittingField) ^ 3 = 2 := by
  have h := (Polynomial.mem_rootSet.mp (cubeTwoRootNumbering.symm a).property).2
  simpa [cubeTwo, sub_eq_zero, map_ofNat] using h

private theorem cubeTwo_cubic_has_integral_cubeRoot (a : Fin 3) :
    ∃ x : 𝓞 (s3CubicField cubeTwoGaloisEquiv a), x ^ 3 = 2 := by
  rw [cubeTwoCubicField_eq_rootField]
  let x : ℚ⟮(cubeTwoRootNumbering.symm a : CubeTwoSplittingField)⟯ :=
    ⟨cubeTwoRootNumbering.symm a, mem_adjoin_simple_self _ _⟩
  exact integral_cubeRoot_of_pow_three_eq_two (show x ^ 3 = 2 by
    exact Subtype.ext (cubeTwo_root_pow a))

private theorem cubeTwo_quadratic_has_integral_zetaThree :
    ∃ z : 𝓞 (s3QuadraticField cubeTwoGaloisEquiv), z ^ 2 + z + 1 = 0 := by
  obtain ⟨e⟩ := cubeTwoQuadraticField_sqrt_neg_three
  let g : ℚ[X] := X ^ 2 - C (-3)
  have ht : ∃ t : g.SplittingField, t ^ 2 = -3 := by
    obtain ⟨t, ht⟩ := (SplittingField.splits g).exists_eval_eq_zero (by
      apply degree_ne_of_natDegree_ne
      simp [g])
    refine ⟨t, sub_eq_zero.mp ?_⟩
    simpa only [g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_neg, Polynomial.map_ofNat, map_neg, map_ofNat, eval_sub, eval_pow, eval_X,
      eval_C, eval_neg, eval_ofNat] using ht
  obtain ⟨t, ht⟩ := ht
  have ht' : (e t) ^ 2 = -3 := by
    simpa only [map_pow, map_neg, map_ofNat] using congrArg e ht
  let z := (e t - 1) / 2
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp only [z]
    linear_combination (1 / 4) * ht'
  have hi : IsIntegral ℤ z := by
    refine ⟨X ^ 2 + X + 1, by monicity; norm_num, ?_⟩
    rw [← aeval_def]
    simpa using hz
  exact ⟨⟨z, hi⟩, Subtype.ext hz⟩

private theorem cubeTwo_has_integral_zetaThree :
    ∃ z : 𝓞 CubeTwoSplittingField, z ^ 2 + z + 1 = 0 := by
  obtain ⟨z, hz⟩ := cubeTwo_quadratic_has_integral_zetaThree
  let f := algebraMap (𝓞 (s3QuadraticField cubeTwoGaloisEquiv)) (𝓞 CubeTwoSplittingField)
  exact ⟨f z, by simpa using congrArg f hz⟩

/-- Every prime over two has local degrees (3, 2) in the splitting field of `X³ − 2`. -/
theorem cubeTwoSplittingField_local_degrees_two (Q : HeightOneSpectrum (𝓞 CubeTwoSplittingField))
    [Q.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 3 ∧ Q.asIdeal.inertiaDeg ℤ = 2 := by
  obtain ⟨a, ha⟩ := integral_cubeRoot_of_pow_three_eq_two (cubeTwo_root_pow 0)
  obtain ⟨z, hz⟩ := cubeTwo_has_integral_zetaThree
  exact cubeTwo_rank_six_local_degree_two Q (finrank_s3 cubeTwoGaloisEquiv) a z ha hz

/-- Every prime over three has local degrees (6, 1) in the splitting field of `X³ − 2`. -/
theorem cubeTwoSplittingField_local_degrees_three (Q : HeightOneSpectrum (𝓞 CubeTwoSplittingField))
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 6 ∧ Q.asIdeal.inertiaDeg ℤ = 1 := by
  obtain ⟨a, ha⟩ := integral_cubeRoot_of_pow_three_eq_two (cubeTwo_root_pow 0)
  obtain ⟨z, hz⟩ := cubeTwo_has_integral_zetaThree
  exact cubeTwo_rank_six_local_degree_three Q (finrank_s3 cubeTwoGaloisEquiv) a z ha hz

/-- Every prime of a cubic root field above two or three has local degrees (3, 1). -/
theorem cubeTwoCubicField_local_degrees (a : Fin 3)
    (Q : HeightOneSpectrum (𝓞 (s3CubicField cubeTwoGaloisEquiv a)))
    {p : ℕ} (hp : p = 2 ∨ p = 3) [Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 3 ∧ Q.asIdeal.inertiaDeg ℤ = 1 := by
  obtain ⟨x, hx⟩ := cubeTwo_cubic_has_integral_cubeRoot a
  exact cubeTwo_rank_three_local_degrees Q (finrank_s3CubicField cubeTwoGaloisEquiv a) x hx hp

/-- Every prime over two has local degrees (1, 2) in the quadratic resolvent. -/
theorem cubeTwoQuadraticField_local_degrees_two
    (Q : HeightOneSpectrum (𝓞 (s3QuadraticField cubeTwoGaloisEquiv)))
    [Q.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 1 ∧ Q.asIdeal.inertiaDeg ℤ = 2 := by
  obtain ⟨z, hz⟩ := cubeTwo_quadratic_has_integral_zetaThree
  exact cubeTwo_rank_two_local_degree_two Q (finrank_s3QuadraticField cubeTwoGaloisEquiv) z hz

/-- Every prime over three has local degrees (2, 1) in the quadratic resolvent. -/
theorem cubeTwoQuadraticField_local_degrees_three
    (Q : HeightOneSpectrum (𝓞 (s3QuadraticField cubeTwoGaloisEquiv)))
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    Q.asIdeal.ramificationIdx ℤ = 2 ∧ Q.asIdeal.inertiaDeg ℤ = 1 := by
  obtain ⟨z, hz⟩ := cubeTwo_quadratic_has_integral_zetaThree
  exact cubeTwo_rank_two_local_degree_three Q (finrank_s3QuadraticField cubeTwoGaloisEquiv) z hz

/-- The local factor of a number field at a rational prime. -/
private noncomputable def rationalPrimeEulerFactor (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (s : ℂ) : ℂ :=
  ∏ P ∈ primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K), (1 - (P.absNorm : ℂ) ^ (-s))⁻¹

/-- If the product of the local degrees equals the field degree, then there is
one prime and the finite Euler factor is the term determined by its residue degree. -/
private theorem rationalPrimeEulerFactor_of_localDegrees
    {K : Type*} [Field K] [NumberField K] {p e f : ℕ} (hp : p.Prime)
    (hdegree : e * f = Module.finrank ℚ K)
    (hlocal : ∀ Q : HeightOneSpectrum (𝓞 K), Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      Q.asIdeal.ramificationIdx ℤ = e ∧ Q.asIdeal.inertiaDeg ℤ = f)
    (s : ℂ) :
    Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = 1 ∧
      rationalPrimeEulerFactor K p s = (1 - ((p ^ f : ℕ) : ℂ) ^ (-s))⁻¹ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP0 : P ≠ ⊥ := by simpa [P] using hp.ne_zero
  have hvalues (q : P.primesOver (𝓞 K)) :
      q.val.ramificationIdx ℤ = e ∧ q.val.inertiaDeg ℤ = f := by
    have : q.val.LiesOver P := q.property.2
    let Q : HeightOneSpectrum (𝓞 K) :=
      ⟨q.val, q.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot hP0 q.val⟩
    exact hlocal Q q.property.2
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  have hsum' : ∑ _q : P.primesOver (𝓞 K), (e * f) = Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank K, ← hsum]
    exact Finset.sum_congr rfl (fun q _ ↦ by rw [(hvalues q).1, (hvalues q).2])
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdegree] at hsum'
  have hc : Fintype.card (P.primesOver (𝓞 K)) = 1 :=
    Nat.mul_right_cancel Module.finrank_pos (hsum'.trans (one_mul _).symm)
  refine ⟨?_, ?_⟩
  · change Nat.card (P.primesOver (𝓞 K)) = 1
    rw [Nat.card_eq_fintype_card, hc]
  unfold rationalPrimeEulerFactor
  change (∏ q ∈ primesOverFinset P (𝓞 K), (1 - (q.absNorm : ℂ) ^ (-s))⁻¹) = _
  rw [Finset.prod_subtype
    (F := (inferInstance : Fintype (P.primesOver (𝓞 K))))
    _ (fun _ ↦ mem_primesOverFinset_iff hP0 (𝓞 K))
    (fun q ↦ (1 - (q.absNorm : ℂ) ^ (-s))⁻¹)]
  have hnorm (q : P.primesOver (𝓞 K)) : q.val.absNorm = p ^ f := by
    have : q.val.IsPrime := q.property.1
    have : q.val.LiesOver P := q.property.2
    rw [← Ideal.absNorm_pow_inertiaDeg P q.val, (hvalues q).2]
    have hn : P.absNorm = p := by
      rw [show P = Ideal.span {(p : ℤ)} from rfl, Ideal.absNorm_span_singleton, Algebra.norm_self]
      simp
    rw [hn]
  simp only [hnorm, Finset.prod_const, Finset.card_univ, hc, pow_one]

/-- At two the splitting field and quadratic resolvent have norm-four Euler terms,
and the cubic root field has a norm-two Euler term. -/
theorem cubeTwo_rationalPrimeEulerFactors_two (a : Fin 3) (s : ℂ) :
    rationalPrimeEulerFactor CubeTwoSplittingField 2 s = (1 - (4 : ℂ) ^ (-s))⁻¹ ∧
    rationalPrimeEulerFactor (s3QuadraticField cubeTwoGaloisEquiv) 2 s =
      (1 - (4 : ℂ) ^ (-s))⁻¹ ∧
    rationalPrimeEulerFactor (s3CubicField cubeTwoGaloisEquiv a) 2 s =
      (1 - (2 : ℂ) ^ (-s))⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (rationalPrimeEulerFactor_of_localDegrees Nat.prime_two
      (show 3 * 2 = Module.finrank ℚ CubeTwoSplittingField from
        (finrank_s3 cubeTwoGaloisEquiv).symm)
      (fun Q hQ ↦ cubeTwoSplittingField_local_degrees_two Q) s).2
  · simpa using (rationalPrimeEulerFactor_of_localDegrees Nat.prime_two
      (show 1 * 2 = Module.finrank ℚ (s3QuadraticField cubeTwoGaloisEquiv) from
        (finrank_s3QuadraticField cubeTwoGaloisEquiv).symm)
      (fun Q hQ ↦ cubeTwoQuadraticField_local_degrees_two Q) s).2
  · simpa using (rationalPrimeEulerFactor_of_localDegrees Nat.prime_two
      (show 3 * 1 = Module.finrank ℚ (s3CubicField cubeTwoGaloisEquiv a) from
        (finrank_s3CubicField cubeTwoGaloisEquiv a).symm)
      (fun Q hQ ↦ cubeTwoCubicField_local_degrees a Q (Or.inl rfl)) s).2

/-- At three each of the three fields has just one norm-three Euler term. -/
theorem cubeTwo_rationalPrimeEulerFactors_three (a : Fin 3) (s : ℂ) :
    rationalPrimeEulerFactor CubeTwoSplittingField 3 s = (1 - (3 : ℂ) ^ (-s))⁻¹ ∧
    rationalPrimeEulerFactor (s3QuadraticField cubeTwoGaloisEquiv) 3 s =
      (1 - (3 : ℂ) ^ (-s))⁻¹ ∧
    rationalPrimeEulerFactor (s3CubicField cubeTwoGaloisEquiv a) 3 s =
      (1 - (3 : ℂ) ^ (-s))⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (rationalPrimeEulerFactor_of_localDegrees Nat.prime_three
      (show 6 * 1 = Module.finrank ℚ CubeTwoSplittingField from
        (finrank_s3 cubeTwoGaloisEquiv).symm)
      (fun Q hQ ↦ cubeTwoSplittingField_local_degrees_three Q) s).2
  · simpa using (rationalPrimeEulerFactor_of_localDegrees Nat.prime_three
      (show 2 * 1 = Module.finrank ℚ (s3QuadraticField cubeTwoGaloisEquiv) from
        (finrank_s3QuadraticField cubeTwoGaloisEquiv).symm)
      (fun Q hQ ↦ cubeTwoQuadraticField_local_degrees_three Q) s).2
  · simpa using (rationalPrimeEulerFactor_of_localDegrees Nat.prime_three
      (show 3 * 1 = Module.finrank ℚ (s3CubicField cubeTwoGaloisEquiv a) from
        (finrank_s3CubicField cubeTwoGaloisEquiv a).symm)
      (fun Q hQ ↦ cubeTwoCubicField_local_degrees a Q (Or.inr rfl)) s).2

/-- Both primes of the quadratic resolvent over the bad rational places ramify in the
cubic extension. Their Euler factors for a nontrivial cubic character are one. -/
theorem cubeTwo_cubicHeckeWeight_two_or_three
    {ψ : Gal(CubeTwoSplittingField/(s3QuadraticField cubeTwoGaloisEquiv)) →* ℂˣ} (hψ : ψ ≠ 1)
    (v : HeightOneSpectrum (𝓞 (s3QuadraticField cubeTwoGaloisEquiv)))
    {p : ℕ} (hp : p = 2 ∨ p = 3) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (s3ArtinRayCharacter cubeTwoGaloisEquiv ψ).toMultiplicativeIdealWeight v.asIdeal = 0 := by
  classical
  let F := s3QuadraticField cubeTwoGaloisEquiv
  let E := CubeTwoSplittingField
  have := isAbelianGalois_over_s3QuadraticField cubeTwoGaloisEquiv
  obtain ⟨P, hP, hPv⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 E)
  let Q : HeightOneSpectrum (𝓞 E) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : Q.asIdeal.LiesOver v.asIdeal := hPv
  have : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans Q.asIdeal v.asIdeal _
  have ht : Q.asIdeal.ramificationIdx ℤ =
      v.asIdeal.ramificationIdx ℤ * Q.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower v.asIdeal Q.asIdeal
  have he : Q.asIdeal.ramificationIdx (𝓞 F) = 3 := by
    rcases hp with rfl | rfl
    · rw [(cubeTwoSplittingField_local_degrees_two Q).1,
        (cubeTwoQuadraticField_local_degrees_two v).1] at ht
      omega
    · rw [(cubeTwoSplittingField_local_degrees_three Q).1,
        (cubeTwoQuadraticField_local_degrees_three v).1] at ht
      omega
  exact primitiveArtinWeight_eq_zero_of_ramified_prime_degree
    (finrank_over_s3QuadraticField cubeTwoGaloisEquiv ▸ Nat.prime_three) hψ v Q
    (he ▸ by decide)

private abbrev CubeTwoResolvent := s3QuadraticField cubeTwoGaloisEquiv

example (h : ExtendedRiemannHypothesis CubeTwoResolvent) : ExtendedRiemannHypothesis ℚ := by
  have := isGalois_s3QuadraticField cubeTwoGaloisEquiv
  have hprime : (Module.finrank ℚ CubeTwoResolvent).Prime := by
    rw [finrank_s3QuadraticField cubeTwoGaloisEquiv]
    exact Nat.prime_two
  exact ((extendedRiemannHypothesis_prime_layer_iff hprime).mp h).1

example (hBase : ExtendedRiemannHypothesis CubeTwoResolvent)
    (hFactors : ∀ ψ : Gal(CubeTwoSplittingField/CubeTwoResolvent) →* ℂˣ,
      ψ ≠ 1 → HeckeGRH (s3ArtinRayCharacter cubeTwoGaloisEquiv ψ)) :
    ExtendedRiemannHypothesis CubeTwoSplittingField := by
  have := isGalois_over_s3QuadraticField cubeTwoGaloisEquiv
  have hprime : (Module.finrank CubeTwoResolvent CubeTwoSplittingField).Prime := by
    rw [finrank_over_s3QuadraticField cubeTwoGaloisEquiv]
    exact Nat.prime_three
  exact (extendedRiemannHypothesis_prime_layer_iff hprime).mpr ⟨hBase, hFactors⟩

example (Q : HeightOneSpectrum (𝓞 CubeTwoResolvent))
    [Q.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {ψ : Gal(CubeTwoResolvent/ℚ) →* ℂˣ} (hψ : ψ ≠ 1) :
    let _ : IsGalois ℚ CubeTwoResolvent := isGalois_s3QuadraticField cubeTwoGaloisEquiv
    let hp : (Module.finrank ℚ CubeTwoResolvent).Prime := by
      rw [finrank_s3QuadraticField cubeTwoGaloisEquiv]
      exact Nat.prime_two
    let _ : IsAbelianGalois ℚ CubeTwoResolvent := isAbelianGalois_of_prime_finrank hp
    (primitiveArtinRayCharacter ψ).toMultiplicativeIdealWeight
      (HeightOneSpectrum.under (𝓞 ℚ) Q).asIdeal = 0 := by
  intro hG hp hA
  exact primitiveArtinWeight_eq_zero_of_ramified_prime_degree hp hψ _ Q (by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int, (cubeTwoQuadraticField_local_degrees_three Q).1]
    decide)

example {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    {ψ : Gal(CubeTwoSplittingField/CubeTwoResolvent) →* ℂˣ} (hψ : ψ ≠ 1)
    (hBase : dedekindZetaC CubeTwoResolvent s = 0)
    (hFactor : heckeLFunctionC (s3ArtinRayCharacter cubeTwoGaloisEquiv ψ) s = 0) :
    dedekindZetaC CubeTwoSplittingField s = 0 := by
  classical
  have := isAbelianGalois_over_s3QuadraticField cubeTwoGaloisEquiv
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  rw [dedekindZetaC_eq_mul_prod_nontrivialArtin (K := CubeTwoResolvent) h₀ hs]
  refine (congrArg₂ (· * ·) hBase ?_).trans (mul_zero 0)
  exact Finset.prod_eq_zero (i := ψ) (by simp [hψ]) hFactor

example (h : S3CubicHeckeGRH) :
    ExtendedRiemannHypothesis CubeTwoSplittingField ∧
      ∀ a : Fin 3, ExtendedRiemannHypothesis (s3CubicField cubeTwoGaloisEquiv a) :=
  s3CubicHeckeGRH_iff_forall_extendedRiemannHypothesis_s3.mp h
    CubeTwoSplittingField cubeTwoGaloisEquiv

#check @s3_regular_character
#check @s3_character_ind_a3
#check @s3_point_action_character
#check @a3_odd_conjugation_swap
#check @card_a3_characters
#check @exists_a3_nontrivial_character
#check @finrank_s3
#check @finrank_s3QuadraticField
#check @finrank_s3CubicField
#check @isGalois_s3QuadraticField
#check @isGalois_over_s3QuadraticField
#check @s3CubicField_not_isGalois
#check @finrank_over_s3QuadraticField
#check @coe_s3QuadraticGaloisEquiv_apply
#check @isCyclic_over_s3QuadraticField
#check @isAbelianGalois_over_s3QuadraticField
#check @s3QuadraticGaloisEquiv
#check @cubeTwoQuadraticField_sqrt_neg_three
#check @cubeTwoCubicField_eq_rootField
#check @cubeTwoSplittingField_local_degrees_two
#check @cubeTwoSplittingField_local_degrees_three
#check @cubeTwoCubicField_local_degrees
#check @cubeTwoQuadraticField_local_degrees_two
#check @cubeTwoQuadraticField_local_degrees_three
#check @cubeTwo_rationalPrimeEulerFactors_two
#check @cubeTwo_rationalPrimeEulerFactors_three
#check @cubeTwo_cubicHeckeWeight_two_or_three

#print axioms cubeTwoQuadraticField_sqrt_neg_three
#print axioms cubeTwoCubicField_eq_rootField
#print axioms s3_regular_character
#print axioms s3_character_ind_a3
#print axioms s3_point_action_character
#print axioms a3_odd_conjugation_swap
#print axioms card_a3_characters
#print axioms exists_a3_nontrivial_character
#print axioms finrank_s3
#print axioms finrank_s3QuadraticField
#print axioms finrank_s3CubicField
#print axioms isGalois_s3QuadraticField
#print axioms isGalois_over_s3QuadraticField
#print axioms s3CubicField_not_isGalois
#print axioms finrank_over_s3QuadraticField
#print axioms coe_s3QuadraticGaloisEquiv_apply
#print axioms isCyclic_over_s3QuadraticField
#print axioms isAbelianGalois_over_s3QuadraticField
#print axioms cubeTwoSplittingField_local_degrees_two
#print axioms cubeTwoSplittingField_local_degrees_three
#print axioms cubeTwoCubicField_local_degrees
#print axioms cubeTwoQuadraticField_local_degrees_two
#print axioms cubeTwoQuadraticField_local_degrees_three
#print axioms cubeTwo_rationalPrimeEulerFactors_two
#print axioms cubeTwo_rationalPrimeEulerFactors_three
#print axioms cubeTwo_cubicHeckeWeight_two_or_three

end ERH
