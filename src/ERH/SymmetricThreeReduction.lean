module

public import ERH.SymmetricThreeCubicZeta
public import ERH.Statements
import ERH.HeckeEquivalence
import ERH.Quadratic
import ERH.Rational
import ERH.Specification

/-! # ERH for S₃ extensions and their cubic subfields from the occurring Hecke factors -/

public section

open NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions

namespace ERH

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- The sextic zeta satisfies ERH exactly when its occurring primitive cubic Hecke
factor satisfies Hecke GRH. -/
theorem dedekindZetaZerosOnLine_s3_iff_heckeGRH
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) :
    DedekindZetaZerosOnLine E ↔ TauCeti.HeckeGRH (s3ArtinRayCharacter e ψ) := by
  rw [heckeGRH_iff_strip_zeros]
  constructor
  · intro h s h₀ h₁ hL
    apply h s h₀ h₁
    rw [dedekindZetaC_s3_eq_mul_cubicFactor_sq e hψ h₀ h₁, hL]
    simp
  · intro h s h₀ h₁ hz
    rw [dedekindZetaC_s3_eq_mul_cubicFactor_sq e hψ h₀ h₁] at hz
    rcases mul_eq_zero.mp hz with hZ | hL
    · exact dedekindZetaZerosOnLine_quadratic _ (finrank_s3QuadraticField e) s h₀ h₁ hZ
    · exact h s h₀ h₁ (by simpa using hL)

/-- A nonnormal cubic subfield satisfies ERH exactly when the same primitive cubic Hecke
factor satisfies Hecke GRH. -/
theorem dedekindZetaZerosOnLine_s3CubicField_iff_heckeGRH
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) (a : Fin 3)
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) :
    DedekindZetaZerosOnLine (s3CubicField e a) ↔ TauCeti.HeckeGRH (s3ArtinRayCharacter e ψ) := by
  rw [heckeGRH_iff_strip_zeros]
  constructor
  · intro h s h₀ h₁ hL
    apply h s h₀ h₁
    rw [dedekindZetaC_s3CubicField_eq_mul_cubicFactor e a hψ h₀ h₁, hL, mul_zero]
  · intro h s h₀ h₁ hz
    rw [dedekindZetaC_s3CubicField_eq_mul_cubicFactor e a hψ h₀ h₁] at hz
    rcases mul_eq_zero.mp hz with hZ | hL
    · exact dedekindZetaZerosOnLine_rat s h₀ h₁ hZ
    · exact h s h₀ h₁ hL

/-- Hecke GRH restricted to the nontrivial primitive cubic characters arising in S₃
extensions. The quadratic base can be real or imaginary. -/
@[expose] def S3CubicHeckeGRH : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ), ψ ≠ 1 →
      TauCeti.HeckeGRH (s3ArtinRayCharacter e ψ)

/-- The restricted family suffices for all sextic S₃ fields and all their cubic subfields,
and follows from ERH for those sextic fields. -/
theorem s3CubicHeckeGRH_iff_forall_dedekindZetaZerosOnLine_s3 :
    S3CubicHeckeGRH ↔
      ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
        (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)),
        DedekindZetaZerosOnLine E ∧ ∀ a : Fin 3, DedekindZetaZerosOnLine (s3CubicField e a) := by
  constructor
  · intro h E _ _ _ e
    obtain ⟨ψ, hψ⟩ := exists_s3_nontrivial_character e
    have hL := h E e ψ hψ
    exact ⟨(dedekindZetaZerosOnLine_s3_iff_heckeGRH e hψ).mpr hL,
      fun a ↦ (dedekindZetaZerosOnLine_s3CubicField_iff_heckeGRH e a hψ).mpr hL⟩
  · intro h E _ _ _ e ψ hψ
    exact (dedekindZetaZerosOnLine_s3_iff_heckeGRH e hψ).mp (h E e).1

/-- ERH for all sextic S₃ fields and their nonnormal cubic subfields is equivalent to
Hecke GRH for exactly the primitive cubic characters that occur in the factorizations. -/
theorem s3CubicHeckeGRH_iff_forall_extendedRiemannHypothesis_s3 :
    S3CubicHeckeGRH ↔
      ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
        (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)),
        ExtendedRiemannHypothesis E ∧ ∀ a : Fin 3, ExtendedRiemannHypothesis (s3CubicField e a) := by
  simpa only [extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine] using
    s3CubicHeckeGRH_iff_forall_dedekindZetaZerosOnLine_s3

end ERH
