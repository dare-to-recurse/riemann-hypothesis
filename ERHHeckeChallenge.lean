module

public import ERH.AbelianArtin
public import TauCeti.GroupTheory.FiniteAbelian.EulerFactor

/-! Independent reference statements for relative factorization and the finite-order equivalence. -/

public section

open NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped IsMulCommutative

namespace ERH

section Factorization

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
theorem dedekindZetaC_eq_prod_primitiveArtin
    (hcont : ∀ ψ : Gal(L/K) →* ℂˣ, HasHeckeContinuation (primitiveArtinRayCharacter ψ))
    {s : ℂ} (hs : s ≠ 1)
    (hhol : ∀ ψ : Gal(L/K) →* ℂˣ, AnalyticAt ℂ (heckeLFunctionC (primitiveArtinRayCharacter ψ)) s) :
    dedekindZetaC L s = ∏ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s := by
  sorry

open Classical in
theorem dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero
    (hcont : ∀ ψ : Gal(L/K) →* ℂˣ, HasHeckeContinuation (primitiveArtinRayCharacter ψ))
    {s : ℂ} (h₁ : s.re < 1)
    (hhol : ∀ ψ : Gal(L/K) →* ℂˣ, AnalyticAt ℂ (heckeLFunctionC (primitiveArtinRayCharacter ψ)) s) :
    dedekindZetaC L s = 0 ↔ ∃ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s = 0 := by
  sorry

end Factorization

theorem forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine
    (hA : ∀ (K : Type) [Field K] [NumberField K], HasPrimitiveHeckeContinuation K) :
    (∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder),
      FiniteOrderHeckeGRH χ hχ) ↔
      (∀ (K : Type) [Field K] [NumberField K], DedekindZetaZerosOnLine K) := by
  sorry

end ERH
