module

public import TauCeti.RepresentationTheory.Symmetric.Standard
public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Restriction
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.Character
import Mathlib.Data.Finite.Perm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Character decompositions for the symmetric group on three points -/

public section

open TauCeti

namespace ERH

/-- The regular character of S₃ is the sum of the trivial and sign characters
and two copies of the standard character. -/
theorem s3_regular_character (g : Equiv.Perm (Fin 3)) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin 3))).character g =
      1 + ((Equiv.Perm.sign g : ℤ) : ℂ)
        + 2 * (standardRepresentation ℂ (Fin 3)).character g := by
  rw [char_standardRepresentation_fin_three]
  by_cases hg : g = 1
  · subst g
    rw [char_ofMulAction]
    norm_num [Fintype.card_perm]
  · have : IsEmpty {x : Equiv.Perm (Fin 3) // g • x = x} := ⟨fun ⟨x, hx⟩ ↦
      hg (mul_right_cancel (show g * x = 1 * x by simpa using hx))⟩
    rw [char_ofMulAction, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs <;> norm_num [hg, hs]

private theorem a3_character_injective {χ : alternatingGroup (Fin 3) →* ℂˣ}
    (hχ : χ ≠ 1) : Function.Injective χ := by
  have : Fact (Nat.card (alternatingGroup (Fin 3))).Prime :=
    ⟨by rw [card_alternatingGroup_fin_three]; exact Nat.prime_three⟩
  exact (MonoidHom.ker_eq_bot_iff χ).mp (χ.ker.eq_bot_or_eq_top_of_prime_card.resolve_right
    (fun h ↦ hχ (MonoidHom.ker_eq_top_iff.mp h)))

private theorem a3_character_add_inv_eq_neg_one {χ : alternatingGroup (Fin 3) →* ℂˣ}
    (hχ : χ ≠ 1) {g : alternatingGroup (Fin 3)} (hg : g ≠ 1) :
    (χ g : ℂ) + ((χ g)⁻¹ : ℂˣ) = -1 := by
  have hz : χ g ≠ 1 := fun h ↦ hg (a3_character_injective hχ (h.trans (map_one χ).symm))
  have hcube : (χ g : ℂ) ^ 3 = 1 := by
    simpa only [map_pow, map_one, Units.coeHom_apply] using
      congrArg (Units.coeHom ℂ) (χ.alternatingGroup_apply_pow_three g)
  have hzne : (χ g : ℂ) ≠ 1 := fun h ↦ hz (Units.ext h)
  have hinv : ((χ g)⁻¹ : ℂˣ) = χ g ^ 2 := by
    apply (eq_inv_of_mul_eq_one_left _).symm
    rw [← pow_succ]
    exact χ.alternatingGroup_apply_pow_three g
  have hpoly : (χ g : ℂ) ^ 2 + (χ g : ℂ) + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hzne)
    linear_combination hcube
  rw [hinv, show ((χ g ^ 2 : ℂˣ) : ℂ) = (χ g : ℂ) ^ 2 from
    map_pow (Units.coeHom ℂ) (χ g) 2]
  linear_combination hpoly

/-- Either nontrivial character of A₃ induces the standard character of S₃. -/
theorem s3_character_ind_a3 (χ : alternatingGroup (Fin 3) →* ℂˣ) (hχ : χ ≠ 1)
    (g : Equiv.Perm (Fin 3)) :
    (indFDRep (FDRep.ofLinearCharacter χ)).character g =
      (standardRepresentation ℂ (Fin 3)).character g := by
  rw [char_standardRepresentation_fin_three]
  by_cases hg : g ∈ alternatingGroup (Fin 3)
  · rw [χ.character_indFDRep_ofLinearCharacter_alternatingGroup ⟨g, hg⟩]
    have hs := Equiv.Perm.mem_alternatingGroup.mp hg
    by_cases hg1 : g = 1
    · subst g
      have he : (⟨1, hg⟩ : alternatingGroup (Fin 3)) = 1 := Subtype.ext rfl
      norm_num [he]
    · simp [hg1, hs]
      have hsub : (⟨g, hg⟩ : alternatingGroup (Fin 3)) ≠ 1 :=
        fun h ↦ hg1 (congrArg Subtype.val h)
      simpa using a3_character_add_inv_eq_neg_one hχ hsub
  · rw [character_indFDRep_eq_zero_of_notMem _ hg]
    have hg1 : g ≠ 1 := fun h ↦ hg (h ▸ Subgroup.one_mem _)
    have hs : Equiv.Perm.sign g = -1 := (Int.units_eq_one_or _).resolve_left
      (fun h ↦ hg (Equiv.Perm.mem_alternatingGroup.mpr h))
    simp [hg1, hs]

/-- The three-point action has character the sum of the trivial and standard characters. -/
theorem s3_point_action_character (g : Equiv.Perm (Fin 3)) :
    (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3)).character g =
      1 + (standardRepresentation ℂ (Fin 3)).character g := by
  rw [char_standardRepresentation]
  ring

/-- Odd conjugation swaps the nontrivial alternating characters. -/
theorem a3_odd_conjugation_swap (χ : alternatingGroup (Fin 3) →* ℂˣ) (hχ : χ ≠ 1)
    {s : Equiv.Perm (Fin 3)} (hs : s ∉ alternatingGroup (Fin 3)) :
    χ.comp (MulAut.conjNormal s : MulAut (alternatingGroup (Fin 3))) = χ⁻¹ ∧ χ⁻¹ ≠ χ :=
  ⟨χ.comp_conjNormal_alternatingGroup_eq_inv hs, by
    rw [← χ.comp_conjNormal_alternatingGroup_eq_inv hs]
    exact χ.comp_conjNormal_alternatingGroup_ne hχ hs⟩

/-- The alternating subgroup has exactly three complex linear characters. -/
theorem card_a3_characters : Nat.card (alternatingGroup (Fin 3) →* ℂˣ) = 3 := by
  have : IsCyclic (alternatingGroup (Fin 3)) :=
    alternatingGroup.isCyclic_of_card_le_three (by simp)
  let _ : CommGroup (alternatingGroup (Fin 3)) := IsCyclic.commGroup
  exact (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ).trans
    card_alternatingGroup_fin_three

/-- The alternating subgroup has a nontrivial complex linear character. -/
theorem exists_a3_nontrivial_character : ∃ χ : alternatingGroup (Fin 3) →* ℂˣ, χ ≠ 1 := by
  have : Finite (alternatingGroup (Fin 3) →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (by rw [card_a3_characters]; decide)
  have : Nontrivial (alternatingGroup (Fin 3) →* ℂˣ) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_a3_characters]; decide)
  exact exists_ne 1

end ERH
