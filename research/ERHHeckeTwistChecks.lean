import ERH.SymmetricThreePrimeSum
import ERH.TwistedRieszCriterion
import TauCeti.NumberTheory.LFunctions.Hecke.RieszRemainder.Family

/-! Checking the inverse-paired remainder and the auxiliary inputs for the S₃ test case. -/

open Filter NumberField Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions

example {K : Type*} [Field K] [NumberField K] (η ξ : PrimitiveRayClassCharacter K) (y : ℝ) :
    finsuppRieszRemainder
      (Finsupp.single η (1 / 2) + Finsupp.single η⁻¹ (1 / 2) -
        (Finsupp.single ξ (1 / 2) + Finsupp.single ξ⁻¹ (1 / 2))) y =
      (η.rieszRemainder y).re - (ξ.rieszRemainder y).re := by
  rw [map_sub, map_add, map_add]
  simp only [Pi.sub_apply, Pi.add_apply, finsuppRieszRemainder_single,
    PrimitiveRayClassCharacter.rieszRemainder_inv, Complex.conj_re]
  ring

namespace ERH

/-- The precise auxiliary inputs of the one-sided criterion suffice for the cubic Hecke
factor. The remainder bound and auxiliary zero avoidance use the same character. -/
theorem heckeGRH_s3_of_twistedRieszRemainderInputs
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ}
    (hψ : ψ ≠ 1)
    (haux : ∀ β ∈ Ioo (1 / 2 : ℝ) 1, ∀ H : ℝ, 0 ≤ H →
      ∃ (𝔫 : Modulus (s3QuadraticField e)) (ξ : RayClassCharacter 𝔫) (C : ℝ) (R : ℝ → ℝ),
        (∀ᶠ y in atTop, R y ≤ C * y ^ β) ∧
        (∀ s : ℂ, 1 < s.re → HasLaplace (fun u ↦ (R (Real.exp u) : ℂ)) s
          (rieszRemainderMellin (heckeLFunctionC (s3ArtinRayCharacter e ψ)) s -
            rieszRemainderMellin (heckeLFunctionC ξ) s)) ∧
        (∀ s : ℂ, β < s.re → s.re < 1 → |s.im| ≤ H → heckeLFunctionC ξ s ≠ 0)) :
    TauCeti.HeckeGRH (s3ArtinRayCharacter e ψ) := by
  apply heckeGRH_s3_of_rightStrip_ne_zero e hψ
  intro ρ h₀ h₁
  obtain ⟨β, hβ, hβρ⟩ := exists_between h₀
  obtain ⟨𝔫, ξ, C, R, hbound, htransform, hbox⟩ :=
    haux β ⟨hβ, hβρ.trans h₁⟩ |ρ.im| (abs_nonneg _)
  exact heckeLFunctionC_ne_zero_of_twistedRieszRemainder_le
    (s3ArtinRayCharacter e ψ) ξ (by linarith) hbound htransform hβρ h₁ hbox

#check @heckeGRH_s3_of_twistedRieszRemainderInputs
#print axioms heckeGRH_s3_of_twistedRieszRemainderInputs

end ERH
