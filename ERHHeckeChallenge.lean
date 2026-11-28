module

public import ERH.FiniteOrderHecke.Statements
public import ERH.Statements

/-! Independent reference statements for the finite-order Hecke bridge. -/

public section

open NumberField TauCeti.GlobalNumberFields

namespace ERH

universe u

variable {K : Type u} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

theorem heckeGRH_induced_iff (η : RayClassCharacter 𝔪) (h : 𝔪 ∣ 𝔫) :
    TauCeti.HeckeGRH (η.induced h) ↔ TauCeti.HeckeGRH η := by
  sorry

theorem finiteOrderHeckeGRH_iff_rayClassCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (η : RayClassCharacter 𝔪) (hη : HeckeCharacter.ofRayClassCharacter 𝔪 η = χ) :
    FiniteOrderHeckeGRH χ hχ ↔ HasHeckeContinuation η ∧ TauCeti.HeckeGRH η := by
  sorry

theorem finiteOrderHeckeGRH_one_iff (K : Type u) [Field K] [NumberField K]
    (h : (1 : HeckeCharacter K).IsFiniteOrder) :
    FiniteOrderHeckeGRH 1 h ↔ DedekindZetaZerosOnLine K := by
  sorry

end ERH
