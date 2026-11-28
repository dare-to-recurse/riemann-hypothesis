module

public import ERH.Abelian
public import ERH.Cyclotomic
public import ERH.CyclotomicSubfields
public import ERH.Quadratic
public import ERH.Statements
public import Main

/-! # Public ERH results over ℚ and its finite abelian extensions -/

public section

namespace ERH

/-- Every zero of the continued Dedekind zeta function of `ℚ` in the open critical strip is
on the critical line, by the inherited Riemann hypothesis. -/
theorem dedekindZetaZerosOnLine_rat :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC ℚ s = 0 →
      s.re = 1 / 2 := by
  intro s h₀ h₁ hz
  have hs : s ≠ 1 := by
    rintro rfl
    simp at h₁
  rw [TauCeti.LFunctions.dedekindZetaC_rat_eq_riemannZeta hs] at hz
  refine riemannZeta_eq_zero_re s hz ?_ hs
  rintro ⟨n, rfl⟩
  simp [Complex.mul_re] at h₀
  linarith [Nat.cast_nonneg (α := ℝ) n]

end ERH
