module

public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Conductor

/-! # The finite-order Hecke zero predicate at the minimal conductor -/

@[expose] public section

open NumberField TauCeti.GlobalNumberFields TauCeti.LFunctions

namespace ERH

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The primitive representative of a finite-order idèle class character is taken at its
minimal conductor, including the real places in its modulus. -/
noncomputable def primitiveRayCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    RayClassCharacter (χ.conductor hχ) :=
  χ.rayClassCharacterAt (χ.conductor hχ) (χ.mem_range_ofRayClassCharacter_conductor hχ)

/-- The canonical continued function agrees with its defining series throughout the
half-plane of absolute convergence. -/
def HasHeckeContinuation (η : RayClassCharacter 𝔪) : Prop :=
  Set.EqOn (heckeLFunctionC η)
    (LSeries (TauCeti.normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction))
    {s | 1 < s.re}

/-- A finite-order idèle class character has a genuine continuation and satisfies Tau Ceti's
critical-line predicate at its minimal conductor. -/
def FiniteOrderHeckeGRH (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) : Prop :=
  HasHeckeContinuation (primitiveRayCharacter χ hχ) ∧
    TauCeti.HeckeGRH (primitiveRayCharacter χ hχ)

end ERH
