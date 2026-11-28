import ERH.SymmetricThreeCharacters
import ERH.SymmetricThreeFields
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Field
import TauCeti.NumberTheory.NumberField.SplittingField

/-! The cubic root field and its quadratic resolvent for `X³ − 2`. -/

noncomputable section

open Polynomial Equiv Equiv.Perm IntermediateField MulAction TauCeti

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

end ERH
