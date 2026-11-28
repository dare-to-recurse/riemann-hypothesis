module

public import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.GroupAction.Orbit.CycleType
public import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.OfMulAction.QuotientToInvariants
public import TauCeti.LinearAlgebra.Charpoly.Permutation
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.GroupAction.Burnside
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.RamificationInertia.Inertia

/-! # Euler factors of fixed fields from permutation characters -/

public section

open NumberField IntermediateField MulAction
open scoped NumberField Pointwise

namespace ERH

section Generic

variable {G X : Type*} [Group G] [MulAction G X] (J : Subgroup G) [J.Normal]

/-- The ambient action descends to the space of orbits of a normal subgroup. -/
@[instance_reducible] def normalSubgroupOrbitAction : MulAction G (orbitRel.Quotient J X) :=
  MulAction.compHom _ (QuotientGroup.mk' J)

attribute [local instance] normalSubgroupOrbitAction

@[simp] theorem normalSubgroupOrbitAction_smul_mk (d : G) (x : X) :
    d • (Quotient.mk'' x : orbitRel.Quotient J X) = Quotient.mk'' (d • x) :=
  orbitRel.Quotient.mk_smul_mk J d x

theorem stabilizer_normalSubgroupOrbit_mk (x : X) :
    stabilizer G (Quotient.mk'' x : orbitRel.Quotient J X) = stabilizer G x ⊔ J := by
  ext d
  rw [mem_stabilizer_iff, normalSubgroupOrbitAction_smul_mk, Quotient.eq'',
    orbitRel_apply, sup_comm, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨j, hj⟩
    change (j : G) • x = d • x at hj
    refine ⟨(j : G), j.property, (j : G)⁻¹ * d, ?_, by simp⟩
    rw [mem_stabilizer_iff, mul_smul, ← hj, inv_smul_smul]
  · rintro ⟨j, hj, s, hs, rfl⟩
    exact ⟨⟨j, hj⟩, by rw [mul_smul, mem_stabilizer_iff.mp hs]; rfl⟩

theorem card_orbit_normalSubgroupOrbit_mk [Finite G] (x : X) :
    Nat.card (orbit G (Quotient.mk'' x : orbitRel.Quotient J X)) =
      Nat.card (orbit G x) / Nat.card (orbit J x) := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G _),
    Nat.card_congr (orbitEquivQuotientStabilizer G x),
    Nat.card_congr (orbitEquivQuotientStabilizer J x), stabilizer_normalSubgroupOrbit_mk]
  change _ = (stabilizer G x).index / (stabilizer J x).index
  have h : stabilizer J x = (stabilizer G x).subgroupOf J := rfl
  rw [h]
  change (stabilizer G x ⊔ J).index = (stabilizer G x).index / (stabilizer G x).relIndex J
  rw [← Subgroup.relIndex_mul_index
      (show stabilizer G x ≤ stabilizer G x ⊔ J from le_sup_left)]
  have hi : 0 < (stabilizer G x).relIndex J :=
    Subgroup.index_pos (H := (stabilizer G x).subgroupOf J)
  rw [Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal,
    Nat.mul_div_cancel_left _ hi]

/-- A generator of the quotient by a normal subgroup has the full ambient orbit
on the space of orbits of that subgroup. -/
theorem orbit_zpowers_normalSubgroupOrbit_mk (d : G) (hd : Subgroup.zpowers d ⊔ J = ⊤) (x : X) :
    orbit (Subgroup.zpowers d) (Quotient.mk'' x : orbitRel.Quotient J X) =
      orbit G (Quotient.mk'' x : orbitRel.Quotient J X) := by
  apply le_antisymm
  · rintro _ ⟨e, rfl⟩
    exact ⟨(e : G), rfl⟩
  · rintro _ ⟨e, rfl⟩
    have he : e ∈ Subgroup.zpowers d ⊔ J := by rw [hd]; exact Subgroup.mem_top e
    obtain ⟨s, hs, j, hj, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp he
    have hjx : j • (Quotient.mk'' x : orbitRel.Quotient J X) = Quotient.mk'' x := by
      rw [normalSubgroupOrbitAction_smul_mk]
      exact Quotient.sound' ⟨⟨j, hj⟩, rfl⟩
    refine ⟨(⟨s, hs⟩ : Subgroup.zpowers d), ?_⟩
    change s • (Quotient.mk'' x : orbitRel.Quotient J X) =
      (s * j) • (Quotient.mk'' x : orbitRel.Quotient J X)
    rw [mul_smul, hjx]

/-- The cyclic action of a quotient element and that of a representative have the
same orbits on the quotient by a normal subgroup. -/
theorem orbit_zpowers_quotient_mk_eq (d : G) (x : orbitRel.Quotient J X) :
    orbit (Subgroup.zpowers (d : G ⧸ J)) x = orbit (Subgroup.zpowers d) x := by
  ext y
  simp only [mem_orbit_iff, subgroup_smul_def]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp e.property
    refine ⟨⟨d ^ n, Subgroup.zpow_mem_zpowers d n⟩, ?_⟩
    change ((d ^ n : G) : G ⧸ J) • x = y
    rwa [QuotientGroup.mk_zpow, hn]
  · rintro ⟨e, he⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp e.property
    refine ⟨⟨(d : G ⧸ J) ^ n, Subgroup.zpow_mem_zpowers _ n⟩, ?_⟩
    change ((d : G ⧸ J) ^ n) • x = y
    rw [← QuotientGroup.mk_zpow, hn]
    exact he

/-- If (d) generates (G/J), its cycles on the (J)-orbits are indexed by
the (G)-orbits upstairs. -/
noncomputable def orbitQuotientEquivZpowersNormalSubgroupOrbit (d : G)
    (hd : Subgroup.zpowers d ⊔ J = ⊤) :
    orbitRel.Quotient G X ≃
      orbitRel.Quotient (Subgroup.zpowers (d : G ⧸ J)) (orbitRel.Quotient J X) := by
  have h (x y : X) : (orbitRel G X) x y ↔
      (orbitRel (Subgroup.zpowers (d : G ⧸ J)) (orbitRel.Quotient J X))
        (Quotient.mk'' x) (Quotient.mk'' y) := by
    rw [orbitRel_apply, orbitRel_apply, orbit_zpowers_quotient_mk_eq J,
      orbit_zpowers_normalSubgroupOrbit_mk J d hd, mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, normalSubgroupOrbitAction_smul_mk J g y⟩
    · rintro ⟨g, hg⟩
      rw [normalSubgroupOrbitAction_smul_mk, Quotient.eq'', orbitRel_apply, mem_orbit_iff] at hg
      obtain ⟨j, hj⟩ := hg
      change (j : G) • x = g • y at hj
      refine ⟨(j : G)⁻¹ * g, ?_⟩
      rw [mul_smul, ← hj, inv_smul_smul]
  refine Equiv.ofBijective (Quotient.map' Quotient.mk'' fun x y hxy ↦ (h x y).mp hxy) ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn' with | h x => ?_
    induction y using Quotient.inductionOn' with | h y => ?_
    exact fun hxy ↦ Quotient.sound' ((h x y).mpr (Quotient.exact' hxy))
  · intro x
    induction x using Quotient.inductionOn' with | h x => ?_
    induction x using Quotient.inductionOn' with | h x => ?_
    exact ⟨Quotient.mk'' x, rfl⟩

@[simp]
theorem orbitQuotientEquivZpowersNormalSubgroupOrbit_mk (d : G)
    (hd : Subgroup.zpowers d ⊔ J = ⊤) (x : X) :
    orbitQuotientEquivZpowersNormalSubgroupOrbit J d hd
      (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' (Quotient.mk'' x) := by
  unfold orbitQuotientEquivZpowersNormalSubgroupOrbit
  rfl

end Generic
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The inertia orbit on the fixed-field coset of a translate has size equal to the
ramification index of its contracted prime. -/
theorem card_inertia_orbit_fixedField_coset (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (H : Subgroup Gal(L/K)) (g : Gal(L/K)) :
    Nat.card (orbit (Q.inertia Gal(L/K)) (g : Gal(L/K) ⧸ H)) =
      ((g⁻¹ • Q).under (𝓞 (fixedField H))).ramificationIdx (𝓞 K) := by
  rw [Subgroup.card_orbit_quotientGroup_mk, Ideal.ramificationIdx_under_fixedField_eq_relIndex,
    Ideal.inertia_smul, TauCeti.map_conj_eq_conj_smul]

/-- The decomposition orbit on a fixed-field coset has size equal to the product of
the ramification index and residue degree of the corresponding contracted prime. -/
theorem card_decomposition_orbit_fixedField_coset (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (H : Subgroup Gal(L/K)) (g : Gal(L/K)) :
    Nat.card (orbit (stabilizer Gal(L/K) Q) (g : Gal(L/K) ⧸ H)) =
      ((g⁻¹ • Q).under (𝓞 (fixedField H))).ramificationIdx (𝓞 K) *
        ((g⁻¹ • Q).under (𝓞 (fixedField H))).inertiaDeg (𝓞 K) := by
  rw [Subgroup.card_orbit_quotientGroup_mk,
    Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    TauCeti.map_conj_eq_conj_smul]

/-- The corresponding residue degree is the decomposition orbit size divided by the
inertia orbit size, also at ramified primes. -/
theorem residue_degree_fixedField_coset (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (H : Subgroup Gal(L/K)) (g : Gal(L/K)) :
    Nat.card (orbit (stabilizer Gal(L/K) Q) (g : Gal(L/K) ⧸ H)) /
      Nat.card (orbit (Q.inertia Gal(L/K)) (g : Gal(L/K) ⧸ H)) =
      ((g⁻¹ • Q).under (𝓞 (fixedField H))).inertiaDeg (𝓞 K) := by
  rw [card_decomposition_orbit_fixedField_coset, card_inertia_orbit_fixedField_coset,
    Nat.mul_div_cancel_left _ (Ideal.ramificationIdx_pos (𝓞 K) _)]

/-- The Frobenius orbit of an inertia-orbit class on the coset space of the
fixed field has length equal to the contracted prime's residue degree. -/
theorem card_frobenius_orbit_fixedField_coset (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (H : Subgroup Gal(L/K)) (g : Gal(L/K)) {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    let D := stabilizer Gal(L/K) Q
    let J := Q.inertia D
    letI := normalSubgroupOrbitAction (X := Gal(L/K) ⧸ H) J
    Nat.card (orbit (Subgroup.zpowers (⟨σ, hσ.mem_stabilizer⟩ : D))
      (Quotient.mk'' (g : Gal(L/K) ⧸ H) : orbitRel.Quotient J (Gal(L/K) ⧸ H))) =
      ((g⁻¹ • Q).under (𝓞 (fixedField H))).inertiaDeg (𝓞 K) := by
  dsimp only
  let D := stabilizer Gal(L/K) Q
  let J := Q.inertia D
  let x : Gal(L/K) ⧸ H := g
  have hI : orbit J x = orbit (Q.inertia Gal(L/K)) x := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val.val, Ideal.coe_mem_inertia.mpr i.property⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨⟨i.val, Ideal.inertia_le_stabilizer Q i.property⟩,
        Ideal.coe_mem_inertia.mp i.property⟩, rfl⟩
  have hd := Ideal.zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ
  rw [orbit_zpowers_normalSubgroupOrbit_mk J _ hd, card_orbit_normalSubgroupOrbit_mk J, hI]
  exact residue_degree_fixedField_coset Q H g

open scoped Classical in
/-- For every prime, the full cycle type of Frobenius on the inertia orbit space
of a fixed-field coset action is the multiset of its residue degrees. -/
theorem fullCycleType_toPerm_inertiaOrbits_eq_map_inertiaDeg
    (p : Ideal (𝓞 K)) [p.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver p]
    (H : Subgroup Gal(L/K)) {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    let D := stabilizer Gal(L/K) Q
    let J := Q.inertia D
    let d : D ⧸ J := (⟨σ, hσ.mem_stabilizer⟩ : D)
    letI := Fintype.ofFinite (orbitRel.Quotient J (Gal(L/K) ⧸ H))
    (toPerm d : Equiv.Perm (orbitRel.Quotient J (Gal(L/K) ⧸ H))).fullCycleType =
      (Finset.univ : Finset (p.primesOver (𝓞 (fixedField H)))).val.map
        (fun P => P.val.inertiaDeg (𝓞 K)) := by
  dsimp only
  let D := stabilizer Gal(L/K) Q
  let J := Q.inertia D
  let d : D := ⟨σ, hσ.mem_stabilizer⟩
  let X := Gal(L/K) ⧸ H
  let := Fintype.ofFinite (orbitRel.Quotient J X)
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  let e₁ : orbitRel.Quotient D X ≃
      orbitRel.Quotient (Subgroup.zpowers (d : D ⧸ J)) (orbitRel.Quotient J X) :=
    orbitQuotientEquivZpowersNormalSubgroupOrbit J d
      (Ideal.zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ)
  let e₂ : orbitRel.Quotient D X ≃ p.primesOver (𝓞 (fixedField H)) :=
    Ideal.orbitQuotientEquivPrimesOver p Q H _
  let e := e₁.symm.trans e₂
  have hcard (ω : orbitRel.Quotient (Subgroup.zpowers (d : D ⧸ J)) (orbitRel.Quotient J X)) :
      Nat.card ω.orbit = (e ω).val.inertiaDeg (𝓞 K) := by
    obtain ⟨x, rfl⟩ := e₁.surjective ω
    induction x using Quotient.inductionOn' with | h x => ?_
    induction x using QuotientGroup.induction_on with | H g => ?_
    rw [show e (e₁ (Quotient.mk'' (g : Gal(L/K) ⧸ H))) =
        e₂ (Quotient.mk'' (g : Gal(L/K) ⧸ H)) by simp [e]]
    rw [show e₁ (Quotient.mk'' (g : Gal(L/K) ⧸ H)) = Quotient.mk'' (Quotient.mk'' (g : Gal(L/K) ⧸ H))
      from orbitQuotientEquivZpowersNormalSubgroupOrbit_mk J d _ _,
      orbitRel.Quotient.orbit_mk, orbit_zpowers_quotient_mk_eq J]
    rw [show (e₂ (Quotient.mk'' (g : Gal(L/K) ⧸ H))).val =
        (g⁻¹ • Q).under (𝓞 (fixedField H)) by
      rw [Ideal.orbitQuotientEquivPrimesOver_mk p Q H _, Ideal.coe_primesOverOfCoset_mk]]
    exact card_frobenius_orbit_fixedField_coset Q H g hσ
  rw [fullCycleType_toPerm_eq_map_card_orbit]
  calc Finset.univ.val.map (fun ω => Nat.card ω.orbit)
    _ = Finset.univ.val.map (fun ω => (e ω).val.inertiaDeg (𝓞 K)) :=
      Multiset.map_congr rfl fun ω _ => hcard ω
    _ = (Finset.univ.val.map e).map (fun P => P.val.inertiaDeg (𝓞 K)) := by
      rw [Multiset.map_map, Function.comp_def]
    _ = _ := by rw [Multiset.map_univ_val_equiv]

end ERH

open MulAction Polynomial Representation

namespace ERH

universe u

variable {D : Type*} {X Y : Type u} [Group D] [MulAction D X] [MulAction D Y]
  [Finite X] [Finite Y]

open scoped Classical in
/-- The product of the factors contributed by the cycles of an element on the inertia orbits. -/
noncomputable def inertiaCycleFactor (X : Type u) [MulAction D X] [Finite X]
    (I : Subgroup D) [I.Normal] (d : D ⧸ I) (z : ℂ) : ℂ :=
  letI := Fintype.ofFinite (orbitRel.Quotient I X)
  ((toPerm d : Equiv.Perm (orbitRel.Quotient I X)).fullCycleType.map (fun n ↦ 1 - z ^ n)).prod

/-- Equality of permutation characters implies equality of the local cycle products on
the inertia-orbit spaces. -/
theorem inertiaCycleFactor_eq_of_fixedBy_eq
    (h : ∀ d : D, Nat.card (fixedBy X d) = Nat.card (fixedBy Y d))
    (I : Subgroup D) [I.Normal] (d : D ⧸ I) (z : ℂ) :
    inertiaCycleFactor X I d z = inertiaCycleFactor Y I d z := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient I X)
  let := Fintype.ofFinite (orbitRel.Quotient I Y)
  obtain ⟨e⟩ := (TauCeti.nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq ℂ).2 h
  let e' := e.ofMulActionOrbitRelQuotient I
  have hc : (ofMulAction ℂ (D ⧸ I) (orbitRel.Quotient I X) d).charpoly =
      (ofMulAction ℂ (D ⧸ I) (orbitRel.Quotient I Y) d).charpoly := by
    rw [← e'.conj_apply_self d, LinearEquiv.charpoly_conj]
  have hp := congrArg Polynomial.reverse hc
  rw [reverse_charpoly_ofMulAction, reverse_charpoly_ofMulAction] at hp
  simpa [inertiaCycleFactor, map_multiset_prod, Multiset.map_map, Function.comp_def] using
    congrArg (Polynomial.evalRingHom z) hp

/-- Quotient by inertia commutes with disjoint union, including on Frobenius cycles. -/
theorem inertiaCycleFactor_sum (I : Subgroup D) [I.Normal] (d : D ⧸ I) (z : ℂ) :
    inertiaCycleFactor (X ⊕ Y) I d z =
      inertiaCycleFactor X I d z * inertiaCycleFactor Y I d z := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient I X)
  let := Fintype.ofFinite (orbitRel.Quotient I Y)
  let := Fintype.ofFinite (orbitRel.Quotient I (X ⊕ Y))
  let e : orbitRel.Quotient I (X ⊕ Y) ≃ orbitRel.Quotient I X ⊕ orbitRel.Quotient I Y :=
    TauCeti.MulAction.orbitRelQuotientSumEquiv
  have he : e.permCongr (toPerm d) =
      Equiv.Perm.sumCongr (toPerm d : Equiv.Perm (orbitRel.Quotient I X))
        (toPerm d : Equiv.Perm (orbitRel.Quotient I Y)) := by
    apply Equiv.ext
    intro xy
    induction d using QuotientGroup.induction_on with
    | H g =>
      rcases xy with x | y
      · induction x using Quotient.inductionOn' with | h x => simp [e, Equiv.permCongr_apply, toPerm_apply]
      · induction y using Quotient.inductionOn' with | h y => simp [e, Equiv.permCongr_apply, toPerm_apply]
  have ht := Equiv.Perm.fullCycleType_permCongr e (toPerm d)
  rw [he, Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition_sumCongr,
    ← Equiv.Perm.fullCycleType_def, ← Equiv.Perm.fullCycleType_def] at ht
  unfold inertiaCycleFactor
  rw [← ht, Multiset.map_add, Multiset.prod_add]

/-- The factor identity for the virtual relation with multiplicities one and two. -/
theorem inertiaCycleFactor_mul_sq_eq_of_fixedBy_add_twice_eq
    {U V : Type u} [MulAction D U] [MulAction D V] [Finite U] [Finite V]
    (h : ∀ d : D, Nat.card (fixedBy X d) + 2 * Nat.card (fixedBy Y d) =
      Nat.card (fixedBy U d) + 2 * Nat.card (fixedBy V d))
    (I : Subgroup D) [I.Normal] (d : D ⧸ I) (z : ℂ) :
    inertiaCycleFactor X I d z * (inertiaCycleFactor Y I d z) ^ 2 =
      inertiaCycleFactor U I d z * (inertiaCycleFactor V I d z) ^ 2 := by
  have hsum (g : D) : Nat.card (fixedBy (X ⊕ (Y ⊕ Y)) g) =
      Nat.card (fixedBy (U ⊕ (V ⊕ V)) g) := by
    simpa only [TauCeti.card_fixedBy_sum, two_mul] using h g
  have hc := inertiaCycleFactor_eq_of_fixedBy_eq hsum I d z
  rw [inertiaCycleFactor_sum (X := X) (Y := Y ⊕ Y),
    inertiaCycleFactor_sum (X := U) (Y := V ⊕ V),
    inertiaCycleFactor_sum (X := Y) (Y := Y),
    inertiaCycleFactor_sum (X := V) (Y := V),
    ← pow_two, ← pow_two] at hc
  exact hc

end ERH


open Ideal IsDedekindDomain

namespace ERH

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The local Euler factor of a fixed field, indexed by the primes over the base place. -/
noncomputable def relativeFixedFieldEulerFactor (v : HeightOneSpectrum (𝓞 K))
    (H : Subgroup Gal(L/K)) (s : ℂ) : ℂ :=
  ∏ P ∈ primesOverFinset v.asIdeal (𝓞 (fixedField H)), (1 - (P.absNorm : ℂ) ^ (-s))⁻¹

omit [IsGalois K L] in
theorem relativeFixedFieldEulerFactor_def (v : HeightOneSpectrum (𝓞 K))
    (H : Subgroup Gal(L/K)) (s : ℂ) :
    relativeFixedFieldEulerFactor v H s =
      ∏ P ∈ primesOverFinset v.asIdeal (𝓞 (fixedField H)), (1 - (P.absNorm : ℂ) ^ (-s))⁻¹ := by
  rw [relativeFixedFieldEulerFactor]

/-- At every finite place, the Frobenius cycle factor on inertia orbits is
the denominator of the local Euler factor of the fixed field. -/
theorem relativeFixedFieldEulerFactor_eq_inv_inertiaCycleFactor (v : HeightOneSpectrum (𝓞 K))
    (Q : HeightOneSpectrum (𝓞 L)) [Q.asIdeal.LiesOver v.asIdeal] (H : Subgroup Gal(L/K))
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q.asIdeal) (s : ℂ) :
    relativeFixedFieldEulerFactor v H s =
      (inertiaCycleFactor (Gal(L/K) ⧸ H)
        (Q.asIdeal.inertia (stabilizer Gal(L/K) Q.asIdeal))
        (⟨σ, hσ.mem_stabilizer⟩ : stabilizer Gal(L/K) Q.asIdeal)
        ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹ := by
  classical
  have : Q.asIdeal.IsPrime := Q.isPrime
  unfold relativeFixedFieldEulerFactor inertiaCycleFactor
  rw [fullCycleType_toPerm_inertiaOrbits_eq_map_inertiaDeg v.asIdeal Q.asIdeal H hσ,
    Multiset.map_map, Function.comp_def]
  have hn (P : v.asIdeal.primesOver (𝓞 (fixedField H))) :
      (((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (P.val.inertiaDeg (𝓞 K))) =
        (P.val.absNorm : ℂ) ^ (-s) := by
    have : P.val.IsPrime := P.property.1
    have : P.val.LiesOver v.asIdeal := P.property.2
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal P.val, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  simp_rw [hn]
  change _ = (∏ P : v.asIdeal.primesOver (𝓞 (fixedField H)),
    (1 - (P.val.absNorm : ℂ) ^ (-s)))⁻¹
  rw [← Finset.prod_inv_distrib, Finset.prod_subtype _
    (fun P ↦ mem_primesOverFinset_iff v.ne_bot _)
    (fun P ↦ (1 - (P.absNorm : ℂ) ^ (-s))⁻¹)]

/-- The virtual permutation character identity with multiplicities (1,2)
gives the corresponding equality of local Dedekind zeta Euler factors at every
prime, including primes ramified in the splitting field. -/
theorem relativeFixedFieldEulerFactor_mul_sq_eq_of_fixedBy_add_twice_eq
    (H₁ H₂ H₃ H₄ : Subgroup Gal(L/K))
    (h : ∀ g : Gal(L/K),
      Nat.card (fixedBy (Gal(L/K) ⧸ H₁) g) + 2 * Nat.card (fixedBy (Gal(L/K) ⧸ H₂) g) =
      Nat.card (fixedBy (Gal(L/K) ⧸ H₃) g) + 2 * Nat.card (fixedBy (Gal(L/K) ⧸ H₄) g))
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    relativeFixedFieldEulerFactor v H₁ s * (relativeFixedFieldEulerFactor v H₂ s) ^ 2 =
      relativeFixedFieldEulerFactor v H₃ s * (relativeFixedFieldEulerFactor v H₄ s) ^ 2 := by
  classical
  obtain ⟨P, hP, hPO⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  let Q : HeightOneSpectrum (𝓞 L) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : Q.asIdeal.LiesOver v.asIdeal := hPO
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q.asIdeal Q.ne_bot
  let D := stabilizer Gal(L/K) Q.asIdeal
  let J := Q.asIdeal.inertia D
  let d : D ⧸ J := (⟨σ, hσ.mem_stabilizer⟩ : D)
  have hc := inertiaCycleFactor_mul_sq_eq_of_fixedBy_add_twice_eq
    (D := D) (X := Gal(L/K) ⧸ H₁) (Y := Gal(L/K) ⧸ H₂) (U := Gal(L/K) ⧸ H₃)
    (V := Gal(L/K) ⧸ H₄) (fun g ↦ h (g : Gal(L/K))) J d ((v.asIdeal.absNorm : ℂ) ^ (-s))
  rw [relativeFixedFieldEulerFactor_eq_inv_inertiaCycleFactor v Q H₁ hσ s,
    relativeFixedFieldEulerFactor_eq_inv_inertiaCycleFactor v Q H₂ hσ s,
    relativeFixedFieldEulerFactor_eq_inv_inertiaCycleFactor v Q H₃ hσ s,
    relativeFixedFieldEulerFactor_eq_inv_inertiaCycleFactor v Q H₄ hσ s]
  have hinv (a b c d : ℂ) (h : a * b ^ 2 = c * d ^ 2) :
      a⁻¹ * b⁻¹ ^ 2 = c⁻¹ * d⁻¹ ^ 2 := by
    simpa only [mul_inv_rev, mul_comm, inv_pow] using congrArg Inv.inv h
  exact hinv _ _ _ _ hc

end ERH
