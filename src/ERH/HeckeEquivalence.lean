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
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions

namespace ERH

/-- Under the analytic continuation and holomorphy hypotheses, Dedekind ERH for all top fields
implies the finite-order Hecke conjecture over a fixed base field. -/
theorem finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine
    (hERH : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    {K : Type} [Field K] [NumberField K] (hK : HasPrimitiveHeckeContinuation K)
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
  have hprim (θ : Gal(E/K) →* ℂˣ) : (primitiveArtinRayCharacter θ).IsPrimitive :=
    primitiveRayCharacter_isPrimitive _ _
  have hcont (θ : Gal(E/K) →* ℂˣ) : HasHeckeContinuation (primitiveArtinRayCharacter θ) :=
    hK.hasHeckeContinuation (hprim θ)
  refine (finiteOrderHeckeGRH_iff_rayClassCharacter _ _ _ hη).mpr ⟨hcont ψ, ?_⟩
  rw [TauCeti.heckeGRH_def]
  intro s hs hd
  obtain ⟨⟨h₀, h₁⟩, _⟩ := hs
  have hhol (θ : Gal(E/K) →* ℂˣ) : AnalyticAt ℂ (heckeLFunctionC (primitiveArtinRayCharacter θ)) s :=
    hK.analyticAt (hprim θ) h₀ h₁
  have hzero : heckeLFunctionC (primitiveArtinRayCharacter ψ) s = 0 := by
    by_contra hn
    have hNF := meromorphicNFOn_heckeLFunctionC (primitiveArtinRayCharacter ψ)
    have ho := (hNF (mem_univ s)).meromorphicOrderAt_eq_zero_iff.mpr hn
    rw [MeromorphicOn.divisor_apply hNF.meromorphicOn (mem_univ s), ho] at hd
    simp at hd
  exact hERH E s h₀ h₁
    ((dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero hcont h₁ hhol).mpr ⟨ψ, hzero⟩)

/-- The reverse implication uses the trivial character of conductor one. -/
theorem dedekindZetaZerosOnLine_of_forall_finiteOrderHeckeGRH (K : Type*) [Field K] [NumberField K]
    (h : ∀ (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder), FiniteOrderHeckeGRH χ hχ) :
    DedekindZetaZerosOnLine K := by
  have hfin : (1 : HeckeCharacter K).IsFiniteOrder :=
    (HeckeCharacter.isFiniteOrder_iff _).mpr ⟨1, by decide, by simp⟩
  exact (finiteOrderHeckeGRH_one_iff K hfin).mp (h 1 hfin)

/-- Universal finite-order Hecke RH is equivalent to universal Dedekind ERH under meromorphic
continuation and strip holomorphy of primitive Hecke L-functions. Class fields are formed in
universe zero, as in the pinned class field theory. -/
theorem forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine
    (hA : ∀ (K : Type) [Field K] [NumberField K], HasPrimitiveHeckeContinuation K) :
    (∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder),
      FiniteOrderHeckeGRH χ hχ) ↔
      (∀ (K : Type) [Field K] [NumberField K], DedekindZetaZerosOnLine K) := by
  constructor
  · intro h K _ _
    exact dedekindZetaZerosOnLine_of_forall_finiteOrderHeckeGRH K (h K)
  · intro h K _ _ χ hχ
    exact finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine h (hA K) χ hχ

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

/-- Dedekind ERH together with primitive continuation and strip holomorphy yields the
critical-line property for every ray presentation, with its finite Euler factors included. -/
theorem heckeGRH_of_forall_dedekindZetaZerosOnLine
    (hERH : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    {K : Type} [Field K] [NumberField K] (hK : HasPrimitiveHeckeContinuation K)
    {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    HasHeckeContinuation η ∧ TauCeti.HeckeGRH η := by
  let χ := HeckeCharacter.ofRayClassCharacter 𝔪 η
  have hχ : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofRayClassCharacter η
  exact (finiteOrderHeckeGRH_iff_rayClassCharacter χ hχ η rfl).mp
    (finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine hERH hK χ hχ)

/-- At the primitive conductor the same implication gives the critical-line predicate for
the minimal-conductor continued L-function. -/
theorem heckeGRH_primitiveRayCharacter_of_forall_dedekindZetaZerosOnLine
    (hERH : ∀ (E : Type) [Field E] [NumberField E], DedekindZetaZerosOnLine E)
    {K : Type} [Field K] [NumberField K] (hK : HasPrimitiveHeckeContinuation K)
    (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    TauCeti.HeckeGRH (primitiveRayCharacter χ hχ) :=
  (heckeGRH_of_forall_dedekindZetaZerosOnLine hERH hK (primitiveRayCharacter χ hχ)).2

end ERH
