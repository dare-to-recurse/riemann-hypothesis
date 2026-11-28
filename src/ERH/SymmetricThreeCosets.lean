module

public import ERH.SymmetricThreeCharacters
import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.RepresentationTheory.Induction.Permutation

/-! # The permutation character relation for the S₃ fixed fields -/

public section

open Equiv.Perm MulAction TauCeti

namespace ERH

private theorem card_fixedBy_equiv {G H X Y : Type*} [Monoid G] [Monoid H]
    [MulAction G X] [MulAction H Y] (f : X ≃ Y) (g : G) (h : H)
    (hf : ∀ x, f (g • x) = h • f x) :
    Nat.card (fixedBy X g) = Nat.card (fixedBy Y h) := by
  exact Nat.card_congr (f.subtypeEquiv fun x ↦ by
    rw [mem_fixedBy, mem_fixedBy, ← hf, f.injective.eq_iff])

open Classical in
private theorem card_fixedBy_quotient_normal {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (g : G) :
    Nat.card (fixedBy (G ⧸ N) g) = if g ∈ N then N.index else 0 := by
  classical
  have hfix (q : G ⧸ N) : q ∈ fixedBy (G ⧸ N) g ↔ g ∈ N := by
    rw [mem_fixedBy]
    change (g : G ⧸ N) * q = q ↔ g ∈ N
    rw [mul_eq_right, QuotientGroup.eq_one_iff]
  split_ifs with hg
  · have he : fixedBy (G ⧸ N) g = Set.univ := Set.eq_univ_of_forall fun q ↦ (hfix q).2 hg
    rw [he]
    exact Nat.card_congr (Equiv.Set.univ _)
  · have : IsEmpty (fixedBy (G ⧸ N) g) := ⟨fun q ↦ hg ((hfix q).1 q.property)⟩
    simp

private theorem card_fixedBy_s3_point_coset {G : Type*} [Group G]
    (e : G ≃* Equiv.Perm (Fin 3)) (a : Fin 3) (g : G) :
    Nat.card (fixedBy (G ⧸ (stabilizer (Equiv.Perm (Fin 3)) a).comap e.toMonoidHom) g) =
    Nat.card (fixedBy (Fin 3) (e g)) := by
  let : MulAction G (Fin 3) := MulAction.compHom _ e.toMonoidHom
  change Nat.card (fixedBy (G ⧸ stabilizer G a) g) = _
  have hO : orbit G a = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨r, hr⟩ := e.surjective (Equiv.swap a x)
    exact ⟨r, by change e r a = x; rw [hr, Equiv.swap_apply_left]⟩
  let f := (orbitEquivQuotientStabilizer G a).symm.trans
    ((Set.equivOfEq hO).trans (Equiv.Set.univ _))
  apply card_fixedBy_equiv f g (e g)
  intro q
  induction q using QuotientGroup.induction_on with
  | H r =>
      change ((orbitEquivQuotientStabilizer G a).symm (QuotientGroup.mk (g * r)) : Fin 3) =
        e g • ((orbitEquivQuotientStabilizer G a).symm (QuotientGroup.mk r) : Fin 3)
      rw [orbitEquivQuotientStabilizer_symm_apply, orbitEquivQuotientStabilizer_symm_apply, mul_smul]
      rfl

/-- The S₃ permutation characters of the whole group, the alternating subgroup, and a point
stabilizer give the additive relation for the three fixed-field zeta functions. -/
theorem s3_fixedBy_coset_relation {G : Type*} [Group G]
    (e : G ≃* Equiv.Perm (Fin 3)) (a : Fin 3) (g : G) :
    Nat.card (fixedBy (G ⧸ (⊥ : Subgroup G)) g) +
        2 * Nat.card (fixedBy (G ⧸ (⊤ : Subgroup G)) g) =
      Nat.card (fixedBy (G ⧸ (alternatingGroup (Fin 3)).comap e.toMonoidHom) g) +
        2 * Nat.card (fixedBy (G ⧸ (stabilizer (Equiv.Perm (Fin 3)) a).comap e.toMonoidHom) g) := by
  classical
  let N := (alternatingGroup (Fin 3)).comap e.toMonoidHom
  have htop : Nat.card (fixedBy (G ⧸ (⊤ : Subgroup G)) g) = 1 := by
    rw [card_fixedBy_quotient_normal, ite_eq_left (Subgroup.mem_top g), Subgroup.index_top]
  have hbot : Nat.card (fixedBy (G ⧸ (⊥ : Subgroup G)) g) =
      Nat.card (fixedBy (Equiv.Perm (Fin 3)) (e g)) := by
    apply card_fixedBy_equiv (QuotientGroup.quotientBot.trans e).toEquiv g (e g)
    intro q
    change e (QuotientGroup.quotientBot (g • q)) = e g * e (QuotientGroup.quotientBot q)
    rw [← map_mul]
    exact congrArg e (quotientBot_equivariant g q)
  have hN : Nat.card (fixedBy (G ⧸ N) g) = if e g ∈ alternatingGroup (Fin 3) then 2 else 0 := by
    rw [card_fixedBy_quotient_normal, show N.index = 2 by
      dsimp [N]
      rw [Subgroup.index_comap_of_surjective _ e.surjective, alternatingGroup.index_eq_two]]
    rfl
  rw [hbot, htop, hN, card_fixedBy_s3_point_coset]
  have hreg := s3_regular_character (e g)
  have hpoint := s3_point_action_character (e g)
  change (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).character
    (e g) = _ at hreg
  rw [char_ofMulAction] at hreg hpoint
  have hs : (if e g ∈ alternatingGroup (Fin 3) then (2 : ℂ) else 0) =
      1 + ((sign (e g) : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or (sign (e g)) with h | h <;> norm_num [mem_alternatingGroup, h]
  apply Nat.cast_injective (R := ℂ)
  push_cast
  change (Nat.card {x : Equiv.Perm (Fin 3) // e g • x = x} : ℂ) + 2 =
    _ + 2 * (Nat.card {x : Fin 3 // e g • x = x} : ℂ)
  rw [hs, hreg, hpoint]
  ring

end ERH
