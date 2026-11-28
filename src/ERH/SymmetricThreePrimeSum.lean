module

public import ERH.HeckePrimeSumCriterion
public import ERH.SymmetricThreeReduction
import ERH.DedekindZeta
import ERH.Quadratic

/-! # A prime-sum criterion for the primitive cubic Hecke factors of S₃ fields -/

public section

open Filter Finset NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Asymptotics

namespace ERH

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Right-strip zero-freeness suffices for Hecke GRH of the cubic factor. Reflecting
zeros of the sextic zeta function uses its Dedekind functional equation. -/
theorem heckeGRH_s3_of_rightStrip_ne_zero
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ}
    (hψ : ψ ≠ 1)
    (hL : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
      heckeLFunctionC (s3ArtinRayCharacter e ψ) s ≠ 0) :
    TauCeti.HeckeGRH (s3ArtinRayCharacter e ψ) := by
  apply (dedekindZetaZerosOnLine_s3_iff_heckeGRH e hψ).mp
  have hE (s : ℂ) (h₀ : 1 / 2 < s.re) (h₁ : s.re < 1) : dedekindZetaC E s ≠ 0 := by
    have hpos : 0 < s.re := by linarith
    rw [dedekindZetaC_s3_eq_mul_cubicFactor_sq e hψ hpos h₁]
    refine mul_ne_zero (fun hz ↦ h₀.ne' ?_) (pow_ne_zero _ (hL s h₀ h₁))
    exact dedekindZetaZerosOnLine_quadratic _ (finrank_s3QuadraticField e) s hpos h₁ hz
  intro s h₀ h₁ hs
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hreflect₀ : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hreflect₁ : (1 - s).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hpos : 0 < (1 - s).re := by linarith
    refine (hE (1 - s) hreflect₀ hreflect₁ ?_).elim
    apply (dedekindZetaC_eq_zero_iff_completed E hpos hreflect₁).mpr
    rw [completedDedekindZeta_one_sub]
    exact (dedekindZetaC_eq_zero_iff_completed E h₀ h₁).mp hs
  · exact heq
  · exact (hE s hgt h₁ hs).elim

/-- A square-root bound with an arbitrary positive exponent loss for the twisted
von Mangoldt sum would prove GRH for the corresponding primitive cubic factor. -/
theorem heckeGRH_s3_of_vonMangoldtSum_isBigO
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ}
    (hψ : ψ ≠ 1)
    (hbound : ∀ ε > (0 : ℝ), (fun n : ℕ ↦ ∑ k ∈ Icc 1 n,
      normCoeff (s3QuadraticField e)
        (IdealArithmeticFunction.vonMangoldtTransform
          (s3ArtinRayCharacter e ψ).toMultiplicativeIdealWeight.toIdealArithmeticFunction) k)
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 + ε)) :
    TauCeti.HeckeGRH (s3ArtinRayCharacter e ψ) := by
  apply heckeGRH_s3_of_rightStrip_ne_zero e hψ
  intro s hs h₁
  obtain ⟨β, hβ₀, hβs⟩ := exists_between hs
  have hβ₁ : β < 1 := hβs.trans h₁
  have h := hbound (β - 1 / 2) (sub_pos.mpr hβ₀)
  rw [show 1 / 2 + (β - 1 / 2) = β by ring] at h
  exact heckeLFunctionC_ne_zero_of_vonMangoldtSum_isBigO _ (by linarith) hβ₁ h hβs

end ERH
