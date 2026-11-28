import ERH.SymmetricThreeFields
import Lib.General.LinearAlgebra.CovolumeComparison
import Mathlib.FieldTheory.LinearDisjoint
import New.Reduction.Data.Existence
import New.Reduction.MainInequality

/-! The scalar specialization and the obstruction to keeping the old auxiliary field. -/

open Filter NumberField

namespace ERH

/-- None of the cubic point-stabilizer fields can embed into the inherited auxiliary
cyclotomic compositum. The latter is abelian over ℚ for every choice of parameters. -/
theorem isEmpty_algHom_s3CubicField_parameters_E
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3) (P : New.Parameters) (s : ℕ) :
    IsEmpty (s3CubicField e a →ₐ[ℚ] P.E s) := by
  refine ⟨fun f ↦ s3CubicField_not_isGalois e a ?_⟩
  have : IsAbelianGalois ℚ (s3CubicField e a) := IsAbelianGalois.of_algHom f
  infer_instance

/-- A non-Galois prime-degree field is linearly disjoint from a finite abelian field.
This permits a compositum construction over the new base. -/
theorem linearDisjoint_of_prime_finrank_not_isGalois
    {k E : Type*} [Field k] [Field E] [Algebra k E]
    (A B : IntermediateField k E) [FiniteDimensional k A] [FiniteDimensional k B]
    [IsAbelianGalois k A] (hB : (Module.finrank k B).Prime) (hn : ¬IsGalois k B) :
    A.LinearDisjoint B := by
  apply IntermediateField.LinearDisjoint.of_inf_eq_bot
  rcases (Nat.dvd_prime hB).mp (IntermediateField.finrank_dvd_of_le_right
    (inf_le_right : A ⊓ B ≤ B)) with hout | hout
  · exact IntermediateField.finrank_eq_one_iff.mp hout
  · have he : A ⊓ B = B := IntermediateField.eq_of_le_of_finrank_le inf_le_right hout.ge
    have hf : B ≤ A := he ▸ inf_le_left
    have : IsAbelianGalois k B := IsAbelianGalois.of_algHom (IntermediateField.inclusion hf)
    exact (hn inferInstance).elim

example (P : New.Parameters) : ∀ᶠ x : ℕ in atTop, ∃ D : New.Data P, D.natX = x := by
  filter_upwards [New.eventually_exists_data P (ε := 1 / 200) (by norm_num) (by norm_num)]
    with x hx
  obtain ⟨D, hD, _⟩ := hx
  exact ⟨D, hD⟩

#check @mul_remainder_le_of_covolume_index_comparison
#check @New.star_inequality
#check @New.eventually_exists_data
#check @isEmpty_algHom_s3CubicField_parameters_E
#check @linearDisjoint_of_prime_finrank_not_isGalois

#print axioms mul_remainder_le_of_covolume_index_comparison
#print axioms New.star_inequality
#print axioms isEmpty_algHom_s3CubicField_parameters_E
#print axioms linearDisjoint_of_prime_finrank_not_isGalois

end ERH
