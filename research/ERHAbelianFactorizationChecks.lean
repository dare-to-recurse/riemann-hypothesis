import ERH.AbelianFactorization
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-! Check the exact relative factorization on the real cyclic cubic subfield of `ℚ(ζ₇)`. -/

noncomputable section

open NumberField
open TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped IsMulCommutative

namespace ERH

private abbrev Seventh := CyclotomicField 7 ℚ

local instance : IsCyclotomicExtension {7} ℚ Seventh :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

local instance : IsAbelianGalois ℚ Seventh := IsCyclotomicExtension.isAbelianGalois {7} ℚ Seventh

private abbrev RealSeventh : IntermediateField ℚ Seventh :=
  (maximalRealSubfield Seventh).toIntermediateField (SubfieldClass.ratCast_mem _)

private theorem realSeventh_degree : Module.finrank ℚ RealSeventh = 3 := by
  change Module.finrank ℚ (maximalRealSubfield Seventh) = 3
  simpa [Nat.totient_prime Nat.prime_seven] using
    TauCeti.IsCyclotomicExtension.Rat.finrank_rat_maximalRealSubfield
      (K := Seventh) 7 (by decide)

example : IsCyclic Gal(RealSeventh/ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply isCyclic_of_prime_card (p := 3)
  rw [IsGalois.card_aut_eq_finrank, realSeventh_degree]

example : heckeLFunctionC (primitiveArtinRayCharacter (1 : Gal(RealSeventh/ℚ) →* ℂˣ)) =
    dedekindZetaC ℚ :=
  heckeLFunctionC_primitiveArtin_one

example (s : ℂ) (h₁ : s.re < 1) :
    dedekindZetaC RealSeventh s =
      ∏ ψ : Gal(RealSeventh/ℚ) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s := by
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  exact dedekindZetaC_eq_prod_primitiveArtin
    (fun ψ ↦ hasHeckeContinuation_rat (primitiveArtinRayCharacter ψ)) hs
    (fun ψ ↦ analyticAt_heckeLFunctionC_rat (primitiveArtinRayCharacter ψ) hs)

example (s : ℂ) (h₁ : s.re < 1) :
    dedekindZetaC RealSeventh s = 0 ↔
      ∃ ψ : Gal(RealSeventh/ℚ) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s = 0 := by
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  exact dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero
    (fun ψ ↦ hasHeckeContinuation_rat (primitiveArtinRayCharacter ψ)) h₁
    (fun ψ ↦ analyticAt_heckeLFunctionC_rat (primitiveArtinRayCharacter ψ) hs)

#check @artinRayClassCharacter
#check @artinHeckeCharacter_apply
#check @artinHeckeCharacter_conductor
#check @primitiveRayCharacter_artin_weight
#check @orderOf_frobenius_inertiaQuotient
#check @abelian_localEulerFactor_full
#check @dedekindZeta_hasProd_relative
#check @prod_eulerFactor_primitiveArtin
#check @dedekindZeta_eq_prod_primitiveArtinSeries
#check @LSeries_primitiveArtin_one
#check @heckeLFunctionC_primitiveArtin_one
#check @dedekindZetaC_eq_prod_primitiveArtin
#check @dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero

#print axioms artinHeckeCharacter_apply
#print axioms artinHeckeCharacter_isFiniteOrder
#print axioms ker_artinHeckeCharacter
#print axioms artinHeckeCharacter_conductor
#print axioms primitiveRayCharacter_artin_weight
#print axioms orderOf_frobenius_inertiaQuotient
#print axioms abelian_localEulerFactor
#print axioms abelian_localEulerFactor_full
#print axioms dedekindZeta_hasProd_relative
#print axioms prod_eulerFactor_primitiveArtin
#print axioms dedekindZeta_eq_prod_primitiveArtinSeries
#print axioms LSeries_primitiveArtin_one
#print axioms heckeLFunctionC_primitiveArtin_one
#print axioms dedekindZetaC_eq_prod_primitiveArtin
#print axioms dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero

end ERH
