module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.CompositionSeries.Basic

/-!
# Prime-degree layers of a solvable Galois extension

The fixed fields of a composition series run from the ambient field down to the
base. Each adjacent extension corresponds to the quotient of the larger
subgroup by the smaller one.
-/

public section

namespace ERH

open IntermediateField
open scoped IsMulCommutative

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]

/-- A subgroup normal in a larger subgroup gives a relative Galois extension of fixed fields
whose Galois group is the relative quotient. -/
theorem fixedField_isGalois_and_aut_equiv_quotient {V U : Subgroup Gal(E/F)} (h : V ≤ U)
    [(V.subgroupOf U).Normal] :
    let L := extendScalars (fixedField_le h)
    IsGalois (fixedField U) L ∧
      Nonempty (U ⧸ V.subgroupOf U ≃* Gal(L/fixedField U)) := by
  let e := subgroupEquivAlgEquiv U
  let W := (V.subgroupOf U).map e.toMonoidHom
  let hnormal : W.Normal := (inferInstance : (V.subgroupOf U).Normal).map _ e.surjective
  have hW : extendScalars (fixedField_le h) = fixedField W := by
    ext x
    simp only [mem_extendScalars, mem_fixedField_iff]
    constructor
    · intro hx σ hσ
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.mp hσ
      exact hx τ (Subgroup.mem_subgroupOf.mp hτ)
    · intro hx σ hσ
      let τ : U := ⟨σ, h hσ⟩
      exact hx (e τ) (Subgroup.mem_map.mpr ⟨τ, hσ, rfl⟩)
  dsimp only
  rw [hW]
  exact ⟨inferInstance, ⟨(QuotientGroup.congr (V.subgroupOf U) W e rfl).trans
    (IsGalois.normalAutEquivQuotient W)⟩⟩

/-- A finite Galois extension with solvable Galois group admits a strictly descending tower
from the top intermediate field to the bottom. Each adjacent extension is Galois of prime
degree, with cyclic Galois group of the same order. -/
theorem exists_prime_cyclic_galois_tower [Group.IsSolvable Gal(E/F)] :
    ∃ (n : ℕ) (t : Fin (n + 1) → IntermediateField F E) (ht : StrictAnti t),
      t 0 = ⊤ ∧ t (Fin.last n) = ⊥ ∧ ∀ i : Fin n,
        let L := extendScalars ((ht (Fin.castSucc_lt_succ (i := i))).le)
        IsGalois (t i.succ) L ∧ IsCyclic Gal(L/t i.succ) ∧
          (Module.finrank (t i.succ) L).Prime ∧
          Nat.card Gal(L/t i.succ) = Module.finrank (t i.succ) L := by
  let wfLT : WellFoundedLT (Subgroup Gal(E/F)) := Finite.to_wellFoundedLT
  let wfGT : WellFoundedGT (Subgroup Gal(E/F)) := Finite.to_wellFoundedGT
  obtain ⟨s⟩ := TauCeti.nonempty_groupCompositionSeries (G := Gal(E/F))
  let t (i : Fin (s.length + 1)) := fixedField (s i)
  have ht : StrictAnti t := by
    intro i j hij
    refine lt_of_le_of_ne (fixedField_le (s.strictMono hij).le) ?_
    intro he
    exact (s.strictMono hij).ne (by
      simpa [t, fixingSubgroup_fixedField] using congrArg fixingSubgroup he.symm)
  refine ⟨s.length, t, ht, by simp [t], by simp [t], ?_⟩
  intro i
  let hnormal := s.normal_subgroupOf_succ i
  let hsimple := s.isSimpleGroup_quotient i
  let Q := s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)
  let hcomm : IsMulCommutative Q := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
  have hQ : (Nat.card Q).Prime := IsSimpleGroup.prime_card
  obtain ⟨hG, ⟨e⟩⟩ := fixedField_isGalois_and_aut_equiv_quotient (s.strictMono
    (Fin.castSucc_lt_succ (i := i))).le
  let L := extendScalars ((ht (Fin.castSucc_lt_succ (i := i))).le)
  change IsGalois (t i.succ) L ∧ IsCyclic Gal(L/t i.succ) ∧ _
  let hGalois : IsGalois (t i.succ) L := hG
  have hcard : (Nat.card Gal(L/t i.succ)).Prime := Nat.card_congr e.toEquiv ▸ hQ
  let hprime : Fact (Nat.card Gal(L/t i.succ)).Prime := ⟨hcard⟩
  have hdeg := IsGalois.card_aut_eq_finrank (t i.succ) L
  exact ⟨hG, isCyclic_of_prime_card rfl, hdeg ▸ hcard, hdeg⟩

end ERH
