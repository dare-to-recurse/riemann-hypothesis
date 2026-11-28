module

public import ERH.DedekindZeta.EulerProduct
public import ERH.Statements
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import ERH.Cyclotomic
import ERH.DedekindZeta
import ERH.Specification
import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Extended Riemann Hypothesis for subfields of rational cyclotomic fields

The relevant characters are the annihilator of the fixing subgroup in the
cyclotomic character correspondence. At a prime coprime to the level, the
Frobenius restricts to the subfield, and its order determines the residue
degree in the local factor. Factors at primes dividing the level are carried
by the explicit finite correction, which is nonzero when `0 < s.re`.

This yields holomorphic divisibility on the strip and the ERH conclusion.
An uncorrected product of primitive factors would additionally identify the
primitive local factors at each prime dividing the level.
-/

public section

open NumberField Ideal AlgHom IsDedekindDomain TauCeti.LFunctions
open scoped NumberField IsMulCommutative

namespace ERH

section

variable {n : ℕ} [NeZero n] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]

private noncomputable def inflatedDirichletCharacter (E : IntermediateField ℚ L)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) : DirichletCharacter ℂ n :=
  MulChar.equivToUnitHom.symm
    (χ.comp ((AlgEquiv.restrictNormalHom E).comp
      (IsCyclotomicExtension.Rat.galEquivZMod n L).symm.toMonoidHom))

private noncomputable def cyclotomicSubfieldFrobenius (E : IntermediateField ℚ L)
    {p : ℕ} (hp : p.Coprime n) : E ≃ₐ[ℚ] E :=
  AlgEquiv.restrictNormalHom E
    ((IsCyclotomicExtension.Rat.galEquivZMod n L).symm (ZMod.unitOfCoprime p hp))

private theorem inflatedDirichletCharacter_apply_unit (E : IntermediateField ℚ L)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) (a : (ZMod n)ˣ) :
    inflatedDirichletCharacter (n := n) E χ a =
      (χ (AlgEquiv.restrictNormalHom E
        ((IsCyclotomicExtension.Rat.galEquivZMod n L).symm a)) : ℂ) := by
  rw [inflatedDirichletCharacter, MulChar.equivToUnitHom_symm_coe]
  rfl

private theorem inflatedDirichletCharacter_apply (E : IntermediateField ℚ L)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) {p : ℕ} (hp : p.Coprime n) :
    inflatedDirichletCharacter (n := n) E χ p = (χ (cyclotomicSubfieldFrobenius E hp) : ℂ) := by
  rw [← ZMod.coe_unitOfCoprime p hp, inflatedDirichletCharacter_apply_unit]
  rfl

open IsCyclotomicExtension.Rat

/-- Inflation identifies the character group of the subfield with the annihilator of its
fixing subgroup. Both groups have cardinality `[E : ℚ]`. -/
private noncomputable def cyclotomicSubfieldCharacterEquiv (E : IntermediateField ℚ L) :
    ((E ≃ₐ[ℚ] E) →* ℂˣ) ≃ intermediateFieldEquivSubgroupChar n L ℂ E := by
  let r : (L ≃ₐ[ℚ] L) →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  have hker : r.ker = E.fixingSubgroup := by
    dsimp [r]
    rw [AlgEquiv.ker_restrictNormalHom]
    exact congrArg IntermediateField.fixingSubgroup E.fieldRange_val
  let inflate : ((E ≃ₐ[ℚ] E) →* ℂˣ) → intermediateFieldEquivSubgroupChar n L ℂ E :=
    fun χ ↦ ⟨inflatedDirichletCharacter E χ, by
      rw [mem_intermediateFieldEquivSubgroupChar_iff]
      intro σ hσ
      have hr : r σ = 1 := MonoidHom.mem_ker.mp (hker ▸ hσ)
      rw [inflatedDirichletCharacter_apply_unit, MulEquiv.symm_apply_apply]
      change (χ (r σ) : ℂ) = 1
      simp [hr]⟩
  have hinj : Function.Injective inflate := by
    intro χ ψ hχψ
    apply MonoidHom.ext
    intro τ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) L τ
    apply Units.val_injective
    have h := congrArg (fun η : intermediateFieldEquivSubgroupChar n L ℂ E ↦
      (η.val : DirichletCharacter ℂ n) (galEquivZMod n L σ)) hχψ
    simpa only [inflate, inflatedDirichletCharacter_apply_unit, MulEquiv.symm_apply_apply] using h
  refine Equiv.ofBijective inflate ⟨hinj, ?_⟩
  by_contra hsurj
  let : Fintype (intermediateFieldEquivSubgroupChar n L ℂ E) := Fintype.ofFinite _
  have hlt := Fintype.card_lt_of_injective_not_surjective inflate hinj hsurj
  have hcard : Nat.card ((E ≃ₐ[ℚ] E) →* ℂˣ) = Nat.card (intermediateFieldEquivSubgroupChar n L ℂ E) := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      card_intermediateFieldEquivSubgroupChar, IsGalois.card_aut_eq_finrank]
  exact (ne_of_lt hlt) (by simpa only [Nat.card_eq_fintype_card] using hcard)

/-- At a prime coprime to the conductor, Frobenius restricts to the subfield and that prime
remains unramified. -/
private theorem subfield_prime_frobenius (E : IntermediateField ℚ L)
    {p : ℕ} [Fact p.Prime] (hp : p.Coprime n)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] :
    IsArithFrobAt (𝓞 ℚ) (cyclotomicSubfieldFrobenius E hp) P ∧
      Algebra.IsUnramifiedAt (𝓞 ℚ) P := by
  obtain ⟨Q, hQ, hQP⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have : Q.IsPrime := hQ
  have : Q.LiesOver P := hQP
  have : Q.LiesOver (span {(p : ℤ)}) := .trans Q P _
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod n L).symm (ZMod.unitOfCoprime p hp)
  have hσZ : IsArithFrobAt ℤ σ Q :=
    (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hp Q σ).2
      (MulEquiv.apply_symm_apply _ _)
  have hσ : IsArithFrobAt (𝓞 ℚ) σ Q :=
    (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).2 hσZ
  constructor
  · have hres := hσ.restrictNormal (M := E)
    rwa [← Q.over_def P] at hres
  · have hnot : (n : 𝓞 ℚ) ∉ Q.under (𝓞 ℚ) := by
      intro hn
      have hnQ : (n : 𝓞 L) ∈ Q := by simpa [Ideal.mem_under] using hn
      have hnZ : (n : ℤ) ∈ (span {(p : ℤ)} : Ideal ℤ) :=
        (Ideal.mem_of_liesOver Q _ (n : ℤ)).2 (by simpa using hnQ)
      apply (Fact.out : p.Prime).coprime_iff_not_dvd.mp hp
      exact Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hnZ)
    have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem L n hnot Q
    exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 ℚ) P Q

private theorem subfield_inertiaDeg_eq_orderOf (E : IntermediateField ℚ L)
    {p : ℕ} [Fact p.Prime] (hp : p.Coprime n)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] :
    orderOf (cyclotomicSubfieldFrobenius E hp) = P.inertiaDeg ℤ := by
  have ⟨hFrob, hUnramified⟩ := subfield_prime_frobenius E hp P
  rw [← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
  exact Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt P hFrob

/-- The Euler denominator over a good rational prime is the product of the linear factors
of the inflated characters. -/
private theorem subfield_local_euler (E : IntermediateField ℚ L)
    {p : ℕ} [Fact p.Prime] (hp : p.Coprime n) (s : ℂ) :
    ∏ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 E), (1 - (absNorm P : ℂ) ^ (-s)) =
      ∏ χ : (E ≃ₐ[ℚ] E) →* ℂˣ, (1 - inflatedDirichletCharacter (n := n) E χ p * (p : ℂ) ^ (-s)) := by
  classical
  let σ := cyclotomicSubfieldFrobenius E hp
  let f := orderOf σ
  have hf : 0 < f := orderOf_pos σ
  have hp' : p.Prime := Fact.out
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using hp'.ne_zero
  have hcard : (primesOverFinset (span {(p : ℤ)}) (𝓞 E)).card =
      Nat.card (E ≃ₐ[ℚ] E) / f := by
    obtain ⟨P, hP, _, hPover⟩ := NumberField.exists_prime_ne_zero_liesOver (K := E) p hp'
    have : P.IsPrime := hP
    have : P.LiesOver (span {(p : ℤ)}) := hPover
    have : Algebra.IsUnramifiedAt (𝓞 ℚ) P := (subfield_prime_frobenius E hp P).2
    have hdeg := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt (p := p) P
    rw [← subfield_inertiaDeg_eq_orderOf E hp P, ← IsGalois.card_aut_eq_finrank] at hdeg
    rw [← Set.ncard_coe_finset, coe_primesOverFinset hp0, ← hdeg, Nat.mul_div_cancel _ hf]
  simp_rw [inflatedDirichletCharacter_apply E _ hp]
  have : NeZero (Monoid.exponent (E ≃ₐ[ℚ] E)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [CommGroup.prod_one_sub_monoidHom_mul, ← hcard, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  obtain ⟨hprime, hover⟩ := (mem_primesOverFinset_iff hp0 (𝓞 E)).mp hP
  have : P.IsPrime := hprime
  have : P.LiesOver (span {(p : ℤ)}) := hover
  rw [← Ideal.absNorm_pow_inertiaDeg (span {(p : ℤ)}) P, Ideal.absNorm_span_singleton,
    Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast,
    ← subfield_inertiaDeg_eq_orderOf E hp P, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul p f (-s), Complex.cpow_nat_mul (p : ℂ) f (-s)]

open scoped Classical in
/-- The zeta function of a cyclotomic subfield matched to the level-`n` Dirichlet factors in
the annihilator of its fixing subgroup. The finite correction records all primes dividing
`n`. It can be canceled anywhere in the open right half-plane. -/
theorem dedekindZetaC_mul_levelCorrection_eq_prod_cyclotomicSubfield (E : IntermediateField ℚ L)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s ≠ 1) :
    dedekindZetaC E s * dedekindZetaLevelCorrection E n s =
      ∏ χ : DirichletCharacter ℂ n with χ ∈ intermediateFieldEquivSubgroupChar n L ℂ E,
        χ.LFunction s := by
  let characters := intermediateFieldEquivSubgroupChar n L ℂ E
  let : Fintype characters := Fintype.ofFinite _
  rw [Finset.prod_subtype (p := (· ∈ characters)) _ (by simp [characters])]
  have h := dedekindZetaC_mul_levelCorrection_eq_prod_LFunction_of_local
    (inflatedDirichletCharacter (n := n) E)
    (fun z _ p hp ↦
      have : Fact p.val.Prime := ⟨p.prop⟩
      subfield_local_euler E (p.prop.coprime_iff_not_dvd.mpr hp) z) hs₀ hs₁
  refine h.trans ?_
  exact (cyclotomicSubfieldCharacterEquiv (n := n) E).prod_comp
    (fun χ : characters ↦ (χ.val : DirichletCharacter ℂ n).LFunction s)

omit [IsAbelianGalois ℚ L] in
open scoped Classical in
/-- On the critical strip, the Dedekind zeta of the full cyclotomic field is the product of
the subfield's zeta and a holomorphic factor. Only the finite level correction is divided out,
so the equality also holds at zeros of either zeta function. -/
theorem exists_analytic_factor_cyclotomicSubfield (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ L] (E : IntermediateField ℚ L) :
    ∃ H : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ H s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC L s = dedekindZetaC E s * H s) := by
  have : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
  let T : IntermediateField ℚ L := ⊤
  let Y := intermediateFieldEquivSubgroupChar n L ℂ E
  let extra (s : ℂ) := ∏ χ : DirichletCharacter ℂ n with χ ∉ Y, χ.LFunction s
  refine ⟨fun s ↦ dedekindZetaLevelCorrection E n s * extra s /
    dedekindZetaLevelCorrection T n s, ?_, ?_⟩
  · intro s hs₀ hs₁
    have hs : s ≠ 1 := by rintro rfl; simp at hs₁
    have han : AnalyticAt ℂ extra s :=
      Finset.analyticAt_fun_prod _ fun χ _ ↦ χ.analyticAt_LFunction (Or.inl hs)
    exact ((analyticAt_dedekindZetaLevelCorrection n s).mul han).div
      (analyticAt_dedekindZetaLevelCorrection n s) (dedekindZetaLevelCorrection_ne_zero n hs₀)
  · intro s hs₀ hs₁
    have hs : s ≠ 1 := by rintro rfl; simp at hs₁
    have htop : dedekindZetaC T s * dedekindZetaLevelCorrection T n s =
        ∏ χ : DirichletCharacter ℂ n, χ.LFunction s := by
      simpa [T] using dedekindZetaC_mul_levelCorrection_eq_prod_cyclotomicSubfield
        (n := n) (⊤ : IntermediateField ℚ L) hs₀ hs
    have hE := dedekindZetaC_mul_levelCorrection_eq_prod_cyclotomicSubfield (n := n) E hs₀ hs
    rw [← mul_div_assoc]
    apply (eq_div_iff (dedekindZetaLevelCorrection_ne_zero n hs₀)).mpr
    rw [show dedekindZetaC L = dedekindZetaC T from
      (dedekindZetaC_eq_of_algEquiv (IntermediateField.topEquiv (F := ℚ) (E := L))).symm, htop,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Y), ← hE]
    ring

end

/-- Every subfield of a finite rational cyclotomic field satisfies pointwise ERH. -/
theorem dedekindZetaZerosOnLine_of_cyclotomic_subfield (n : ℕ) [NeZero n]
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
    (E : IntermediateField ℚ L) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC E s = 0 → s.re = 1 / 2 := by
  intro s hs₀ hs₁ hz
  obtain ⟨H, -, hFactor⟩ := exists_analytic_factor_cyclotomicSubfield n E
  apply dedekindZetaZerosOnLine_of_isCyclotomicExtension n L s hs₀ hs₁
  rw [hFactor s hs₀ hs₁, hz, zero_mul]

/-- Every subfield of a finite rational cyclotomic field satisfies the adopted ERH statement. -/
theorem extendedRiemannHypothesis_of_cyclotomic_subfield (n : ℕ) [NeZero n]
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
    (E : IntermediateField ℚ L) : ExtendedRiemannHypothesis E :=
  (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine E).mpr
    (dedekindZetaZerosOnLine_of_cyclotomic_subfield n L E)

end ERH
