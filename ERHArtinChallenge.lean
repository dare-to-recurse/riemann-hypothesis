module

public import ERH.AbelianArtin
public import TauCeti.GroupTheory.FiniteAbelian.EulerFactor

/-! Independent reference statements for primitive continuation and the relative zeta product. -/

public section

open NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped IsMulCommutative

namespace ERH

universe u

section Continuation

variable {K : Type u} [Field K] [NumberField K] {𝔪 : Modulus K}

theorem hasHeckeContinuation_of_isPrimitive (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) :
    Set.EqOn (heckeLFunctionC η)
      (LSeries (normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction)) {s | 1 < s.re} := by
  sorry

theorem analyticAt_heckeLFunctionC_of_isPrimitive (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : AnalyticAt ℂ (heckeLFunctionC η) s := by
  sorry

end Continuation

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

open Classical in
theorem dedekindZeta_eq_prod_primitiveArtinSeries (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta L s =
      ∏ ψ : Gal(L/K) →* ℂˣ,
        LSeries (normCoeff K
          (primitiveArtinRayCharacter ψ).toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  sorry

open Classical in
theorem dedekindZetaC_eq_prod_primitiveArtin {s : ℂ} (h₀ : 0 < s.re) (hs : s ≠ 1) :
    dedekindZetaC L s =
      ∏ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s := by
  sorry

open Classical in
theorem dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    dedekindZetaC L s = 0 ↔
      ∃ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s = 0 := by
  sorry

end ERH
