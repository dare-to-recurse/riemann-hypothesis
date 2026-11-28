module

public import ERH.Statements
import Main
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic

/-! # Extended Riemann Hypothesis for quadratic number fields -/

public section

open NumberField TauCeti.LFunctions TauCeti.Multiquadratic

namespace ERH

/-- Both real and imaginary quadratic fields satisfy ERH by the continued factorization
into the Riemann zeta function and a quadratic Dirichlet L-function. -/
theorem dedekindZetaZerosOnLine_quadratic (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 →
      s.re = 1 / 2 := by
  intro s h₀ h₁ hz
  have hs : s ≠ 1 := by
    rintro rfl
    simp at h₁
  rw [dedekindZetaC_eq_riemannZeta_mul_LFunction hK hs, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact LFunction_eq_zero_re 1 1 s h₀ h₁ (by rwa [DirichletCharacter.LFunction_modOne_eq])
  · have := (isFundamentalDiscr_discr hK).neZero_natAbs
    exact LFunction_eq_zero_re _ _ s h₀ h₁ hz

end ERH
