module

public import ERH.Statements
public import Mathlib.NumberTheory.Cyclotomic.Basic
import ERH.Specification
import Main
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Cyclotomic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # Extended Riemann Hypothesis for cyclotomic number fields -/

public section

namespace ERH

/-- The continued Dedekind zeta of a cyclotomic number field satisfies ERH by the primitive
Dirichlet factorization. The hypothesis on the conductor is `NeZero n`, which includes `1`
and `2`. -/
theorem dedekindZetaZerosOnLine_of_isCyclotomicExtension (n : ℕ) [NeZero n] (K : Type*)
    [Field K] [NumberField K] [cyclotomic : IsCyclotomicExtension {n} ℚ K] :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 →
      s.re = 1 / 2 := by
  intro s h₀ h₁ hz
  have hs : s ≠ 1 := by
    rintro rfl
    simp at h₁
  rw [TauCeti.LFunctions.dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) hs] at hz
  obtain ⟨χ, -, hχ⟩ := Finset.prod_eq_zero_iff.mp hz
  exact LFunction_eq_zero_re χ.conductor χ.primitiveCharacter s h₀ h₁ hχ

/-- Every cyclotomic number field satisfies the adopted continuation-based ERH statement. -/
theorem extendedRiemannHypothesis_of_isCyclotomicExtension (n : ℕ) [NeZero n] (K : Type*)
    [Field K] [NumberField K] [cyclotomic : IsCyclotomicExtension {n} ℚ K] :
    ExtendedRiemannHypothesis K :=
  (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr
    (dedekindZetaZerosOnLine_of_isCyclotomicExtension n K)

end ERH
