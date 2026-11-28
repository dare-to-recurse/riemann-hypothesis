module

public import ERH.FiniteOrderHecke.Statements
public import ERH.Statements

/-! Independent reference statements for universal finite-order Hecke RH and Dedekind ERH. -/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.LFunctions

namespace ERH

universe u

theorem heckeGRH_iff_strip_zeros {K : Type u} [Field K] [NumberField K] {𝔪 : Modulus K}
    (η : RayClassCharacter 𝔪) :
    TauCeti.HeckeGRH η ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → heckeLFunctionC η s = 0 → s.re = 1 / 2 := by
  sorry

theorem forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine :
    (∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder),
      FiniteOrderHeckeGRH χ hχ) ↔
      (∀ (K : Type) [Field K] [NumberField K], DedekindZetaZerosOnLine K) := by
  sorry

theorem forall_finiteOrderHeckeGRH_iff_forall_extendedRiemannHypothesis :
    (∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder),
      FiniteOrderHeckeGRH χ hχ) ↔
      (∀ (K : Type) [Field K] [NumberField K], ExtendedRiemannHypothesis K) := by
  sorry

end ERH
