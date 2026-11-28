module

public import ERH.Statements
import ERH.Rational
import ERH.Specification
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
  · exact dedekindZetaZerosOnLine_rat s h₀ h₁ ((dedekindZetaC_rat_eq_riemannZeta hs).trans hz)
  · have := (isFundamentalDiscr_discr hK).neZero_natAbs
    exact LFunction_eq_zero_re _ _ s h₀ h₁ hz

/-- Every quadratic number field satisfies the adopted continuation-based ERH statement. -/
theorem extendedRiemannHypothesis_quadratic (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) : ExtendedRiemannHypothesis K :=
  (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr
    (dedekindZetaZerosOnLine_quadratic K hK)

end ERH
