module

public import ERH.AbelianFactorization
public import ERH.CyclicClassField
import ERH.DedekindZeta
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-! # Finite-order Hecke RH and Dedekind ERH -/

public section

open Complex Set NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions

namespace ERH

universe u

/-- For a genuine continued Hecke function holomorphic in the strip, its positive divisor
and its pointwise zeros give equivalent critical-line predicates. -/
theorem heckeGRH_iff_strip_zeros {K : Type u} [Field K] [NumberField K] {𝔪 : Modulus K}
    (η : RayClassCharacter 𝔪) :
    TauCeti.HeckeGRH η ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → heckeLFunctionC η s = 0 → s.re = 1 / 2 := by
  have h₂ : 1 < (2 : ℂ).re := by norm_num
  have hne : heckeLFunctionC η 2 ≠ 0 := by
    rw [heckeLFunctionC_eq_LSeries_of_hasHeckeContinuation η (hasHeckeContinuation η) h₂]
    have h := summable_idealTerm_of_unitary_of_one_lt_re η.toUnitaryIdealWeight h₂
    simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      RayClassCharacter.val_toUnitaryIdealWeight] at h ⊢
    exact η.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm h
  have hnf := meromorphicNFOn_heckeLFunctionC η
  have ho := (hnf (mem_univ (2 : ℂ))).meromorphicOrderAt_eq_zero_iff.mpr hne
  have htop (s : ℂ) : meromorphicOrderAt (heckeLFunctionC η) s ≠ ⊤ :=
    hnf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 2) (mem_univ s) (by rw [ho]; simp)
  have hz (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1) :
      0 < MeromorphicOn.divisor (heckeLFunctionC η) univ s ↔ heckeLFunctionC η s = 0 := by
    rw [MeromorphicOn.divisor_apply hnf.meromorphicOn (mem_univ s),
      ← WithTop.coe_lt_coe, WithTop.coe_untop₀_of_ne_top (htop s)]
    have hs : s ≠ 1 := by rintro rfl; simp at h₁
    exact (analyticAt_heckeLFunctionC η h₀ hs).meromorphicOrderAt_pos_iff_eq_zero
  rw [TauCeti.heckeGRH_def]
  constructor
  · intro h s h₀ h₁ hs
    exact h s ⟨⟨h₀, h₁⟩, mem_univ _⟩ ((hz s h₀ h₁).mpr hs)
  · rintro h s ⟨⟨h₀, h₁⟩, _⟩ hs
    exact h s h₀ h₁ ((hz s h₀ h₁).mp hs)

/-- Dedekind ERH for all top fields implies finite-order Hecke RH over a fixed base
by transfer to the cyclic class field. -/
theorem finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine
    (hERH : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    {K : Type} [Field K] [NumberField K]
    (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    FiniteOrderHeckeGRH χ hχ := by
  let E := heckeClassField χ hχ
  let ψ := heckeClassFieldCharacter χ hχ
  have hEq : artinHeckeCharacter ψ = χ := by
    apply DFunLike.ext
    intro c
    rw [artinHeckeCharacter_apply]
    exact heckeClassFieldCharacter_ideleClassArtinMap χ hχ c
  have hη : HeckeCharacter.ofRayClassCharacter _ (primitiveArtinRayCharacter ψ) = χ :=
    (ofRayClassCharacter_primitiveRayCharacter _ _).trans hEq
  refine (finiteOrderHeckeGRH_iff_rayClassCharacter _ _ _ hη).mpr
    ⟨hasHeckeContinuation _, (heckeGRH_iff_strip_zeros _).mpr ?_⟩
  intro s h₀ h₁ hzero
  exact hERH E s h₀ h₁
    ((dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero h₀ h₁).mpr ⟨ψ, hzero⟩)

/-- The reverse implication uses the trivial character of conductor one. -/
theorem dedekindZetaZerosOnLine_of_forall_finiteOrderHeckeGRH (K : Type*) [Field K] [NumberField K]
    (h : ∀ (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder), FiniteOrderHeckeGRH χ hχ) :
    DedekindZetaZerosOnLine K := by
  have hfin : (1 : HeckeCharacter K).IsFiniteOrder :=
    (HeckeCharacter.isFiniteOrder_iff _).mpr ⟨1, by decide, by simp⟩
  exact (finiteOrderHeckeGRH_one_iff K hfin).mp (h 1 hfin)

/-- Universal finite-order Hecke RH is equivalent to universal Dedekind ERH.
Class fields are formed in universe zero, as in the pinned class field theory. -/
theorem forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine :
    (∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder),
      FiniteOrderHeckeGRH χ hχ) ↔
      (∀ (K : Type) [Field K] [NumberField K], DedekindZetaZerosOnLine K) := by
  constructor
  · intro h K _ _
    exact dedekindZetaZerosOnLine_of_forall_finiteOrderHeckeGRH K (h K)
  · intro h K _ _ χ hχ
    exact finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine h χ hχ

/-- The same universal equivalence in the adopted Formal Conjectures formulation. -/
theorem forall_finiteOrderHeckeGRH_iff_forall_extendedRiemannHypothesis :
    (∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder),
      FiniteOrderHeckeGRH χ hχ) ↔
      (∀ (K : Type) [Field K] [NumberField K], ExtendedRiemannHypothesis K) := by
  rw [forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine]
  constructor
  · intro h K _ _
    exact (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr (h K)
  · intro h K _ _
    exact (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mp (h K)

/-- Universal ERH in universe zero gives the Formal Conjectures statement in every universe,
since each number field is finite-dimensional over ℚ and zeta is invariant under ℚ-isomorphism. -/
theorem extendedRiemannHypothesis_of_forall_dedekindZetaZerosOnLine
    (h : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    (K : Type*) [Field K] [NumberField K] : ExtendedRiemannHypothesis K := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃ₐ[ℚ] K := Shrink.algEquiv ℚ K
  have : NumberField (Shrink.{0} K) :=
    NumberField.of_ringEquiv K (Shrink.{0} K) e.symm.toRingEquiv
  apply (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr
  intro s h₀ h₁ hz
  exact h (Shrink.{0} K) s h₀ h₁ (by rwa [dedekindZetaC_eq_of_algEquiv e])

/-- Dedekind ERH gives the critical-line property for every ray presentation,
with its finite Euler correction included. -/
theorem heckeGRH_of_forall_dedekindZetaZerosOnLine
    (hERH : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    HasHeckeContinuation η ∧ TauCeti.HeckeGRH η := by
  let χ := HeckeCharacter.ofRayClassCharacter 𝔪 η
  have hχ : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofRayClassCharacter η
  exact (finiteOrderHeckeGRH_iff_rayClassCharacter χ hχ η rfl).mp
    (finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine hERH χ hχ)

/-- At the primitive conductor the same implication gives the critical-line predicate for
the minimal-conductor continued L-function. -/
theorem heckeGRH_primitiveRayCharacter_of_forall_dedekindZetaZerosOnLine
    (hERH : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    {K : Type} [Field K] [NumberField K]
    (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    TauCeti.HeckeGRH (primitiveRayCharacter χ hχ) :=
  (heckeGRH_of_forall_dedekindZetaZerosOnLine hERH (primitiveRayCharacter χ hχ)).2

end ERH
