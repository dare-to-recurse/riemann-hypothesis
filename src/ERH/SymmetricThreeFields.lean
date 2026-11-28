module

public import TauCeti.GroupTheory.Perm.FinThree.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Basic

/-! # The quadratic and cubic fixed fields of an S₃ extension -/

public section

open Equiv.Perm IntermediateField MulAction NumberField TauCeti

namespace ERH

variable {E : Type*} [Field E] [NumberField E]

/-- The S₃ quadratic field is fixed by the even permutations. -/
abbrev s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) : IntermediateField ℚ E :=
  fixedField ((alternatingGroup (Fin 3)).comap e.toMonoidHom)

/-- A cubic field is fixed by the subgroup stabilizing one of the three points. -/
abbrev s3CubicField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3) : IntermediateField ℚ E :=
  fixedField ((stabilizer (Equiv.Perm (Fin 3)) a).comap e.toMonoidHom)

variable [IsGalois ℚ E]

theorem finrank_s3 (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    Module.finrank ℚ E = 6 := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  decide

theorem finrank_s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    Module.finrank ℚ (s3QuadraticField e) = 2 := by
  rw [s3QuadraticField, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField,
    Subgroup.index_comap_of_surjective (alternatingGroup (Fin 3)) e.surjective,
    alternatingGroup.index_eq_two]

theorem finrank_s3CubicField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3) :
    Module.finrank ℚ (s3CubicField e a) = 3 := by
  rw [s3CubicField, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField,
    Subgroup.index_comap_of_surjective (stabilizer (Equiv.Perm (Fin 3)) a) e.surjective]
  have h := (stabilizer (Equiv.Perm (Fin 3)) a).index_mul_card
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  rw [card_stabilizer_perm_fin_three, h6] at h
  omega

theorem isGalois_s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    IsGalois ℚ (s3QuadraticField e) :=
  IsGalois.of_fixedField_normal_subgroup _

omit [IsGalois ℚ E] in
theorem isGalois_over_s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    IsGalois (s3QuadraticField e) E :=
  IsGalois.of_fixed_field _ _

theorem s3CubicField_not_isGalois (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3) :
    ¬ IsGalois ℚ (s3CubicField e a) := by
  intro h
  have hn := IsGalois.fixingSubgroup_normal_of_isGalois (s3CubicField e a)
  rw [s3CubicField, fixingSubgroup_fixedField] at hn
  have himage := hn.map e.toMonoidHom e.surjective
  rw [Subgroup.map_comap_eq_self_of_surjective e.surjective] at himage
  exact not_normal_stabilizer_perm_fin_three a himage

theorem finrank_over_s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    Module.finrank (s3QuadraticField e) E = 3 := by
  have h := Module.finrank_mul_finrank ℚ (s3QuadraticField e) E
  rw [finrank_s3QuadraticField e, finrank_s3 e] at h
  omega

omit [IsGalois ℚ E] in
/-- The Galois group over the quadratic field acts by the even permutations. -/
noncomputable def s3QuadraticGaloisEquiv (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    Gal(E/(s3QuadraticField e)) ≃* alternatingGroup (Fin 3) :=
  let A := alternatingGroup (Fin 3)
  let f := e.toMonoidHom
  (subgroupEquivAlgEquiv (A.comap f)).symm.trans
    (MulEquiv.ofBijective (f.subgroupComap A)
      ⟨f.subgroupComap_injective A e.injective, f.subgroupComap_surjective A e.surjective⟩)

omit [IsGalois ℚ E] in
theorem coe_s3QuadraticGaloisEquiv_apply (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (σ : Gal(E/(s3QuadraticField e))) :
    (s3QuadraticGaloisEquiv e σ : Equiv.Perm (Fin 3)) = e (σ.restrictScalars ℚ) := by
  unfold s3QuadraticGaloisEquiv
  rfl

theorem isCyclic_over_s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    IsCyclic Gal(E/(s3QuadraticField e)) := by
  have := isGalois_over_s3QuadraticField e
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply isCyclic_of_prime_card (p := 3)
  rw [IsGalois.card_aut_eq_finrank, finrank_over_s3QuadraticField e]

theorem isAbelianGalois_over_s3QuadraticField (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    IsAbelianGalois (s3QuadraticField e) E := by
  have := isGalois_over_s3QuadraticField e
  have := isCyclic_over_s3QuadraticField e
  exact IsAbelianGalois.of_isCyclic _ _

end ERH
