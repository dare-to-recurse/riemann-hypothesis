module

public import ERH.Statements
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
import ERH.DedekindZeta
import TauCeti.Analysis.Meromorphic.Order

/-! # Equivalences between ERH statements -/

public section

open Complex Set TauCeti.LFunctions

namespace ERH

/-- Away from the pole, the continued zeta is analytic and has finite order. Finiteness ensures
that taking the integer-valued divisor preserves the order of the analytic germ. -/
private theorem divisor_pos_iff_dedekindZetaC_eq_zero (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : s ≠ 1) :
    0 < MeromorphicOn.divisor (dedekindZetaC K) univ s ↔ dedekindZetaC K s = 0 := by
  rw [MeromorphicOn.divisor_apply (meromorphic_dedekindZetaC K).meromorphicOn (mem_univ s),
    ← WithTop.coe_lt_coe, WithTop.coe_untop₀_of_ne_top (meromorphicOrderAt_dedekindZetaC_ne_top K s)]
  exact (analyticAt_dedekindZetaC K hs).meromorphicOrderAt_pos_iff_eq_zero

/-- Tau Ceti's divisor formulation of ERH agrees with the pointwise statement for every number
field. The simple pole at `1` ensures that the continuation has no zero germ. -/
theorem dedekindERH_iff_dedekindZetaZerosOnLine (K : Type*) [Field K] [NumberField K] :
    TauCeti.DedekindERH K ↔ DedekindZetaZerosOnLine K := by
  rw [TauCeti.dedekindERH_def]
  constructor
  · intro h s h0 h1 hz
    have hs : s ≠ 1 := by rintro rfl; simp at h1
    exact h s ⟨⟨h0, h1⟩, mem_univ _⟩ ((divisor_pos_iff_dedekindZetaC_eq_zero K hs).2 hz)
  · intro h s hs hd
    obtain ⟨⟨h0, h1⟩, _⟩ := hs
    have hs : s ≠ 1 := by rintro rfl; simp at h1
    exact h s h0 h1 ((divisor_pos_iff_dedekindZetaC_eq_zero K hs).1 hd)

/-- The completed Dedekind functional equation reflects zeros within the critical strip.
Consequently, zero-freeness in its right half implies the pointwise ERH statement. -/
theorem dedekindZetaZerosOnLine_of_rightStrip_ne_zero (K : Type*) [Field K] [NumberField K]
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → dedekindZetaC K s ≠ 0) :
    DedekindZetaZerosOnLine K := by
  intro s h₀ h₁ hs
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hreflect₀ : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hreflect₁ : (1 - s).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hpos : 0 < (1 - s).re := by linarith
    refine (h (1 - s) hreflect₀ hreflect₁ ?_).elim
    apply (dedekindZetaC_eq_zero_iff_completed K hpos hreflect₁).mpr
    rw [completedDedekindZeta_one_sub]
    exact (dedekindZetaC_eq_zero_iff_completed K h₀ h₁).mp hs
  · exact heq
  · exact (h s hgt h₁ hs).elim

/-- Tau Ceti's continued Dedekind zeta satisfies the Formal Conjectures continuation predicate. -/
theorem isDedekindZeta_dedekindZetaC (K : Type*) [Field K] [NumberField K] :
    IsDedekindZeta K (dedekindZetaC K) := by
  refine ⟨?_, fun _ hs ↦ dedekindZetaC_eq_dedekindZeta K hs⟩
  intro s hs
  have hAnalytic := analyticAt_dedekindZetaC K (mem_compl_singleton_iff.mp hs)
  exact hAnalytic.differentiableAt.differentiableWithinAt

/-- Existence and uniqueness of the continuation identify the Formal Conjectures statement
with the pointwise one for Tau Ceti's continued Dedekind zeta. -/
theorem extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine
    (K : Type*) [Field K] [NumberField K] :
    ExtendedRiemannHypothesis K ↔ DedekindZetaZerosOnLine K := by
  constructor
  · intro h
    exact h (dedekindZetaC K) (isDedekindZeta_dedekindZetaC K)
  · intro h Z hZ s h₀ h₁ hz
    have hs : s ≠ 1 := by
      rintro rfl
      simp at h₁
    have hEq := eqOn_dedekindZetaC_of_eqOn_dedekindZeta K
      (fun z hz ↦ hZ.1.analyticOnNhd isOpen_compl_singleton z (mem_compl_singleton_iff.mpr hz))
      (fun z hz ↦ hZ.2 z hz)
    exact h s h₀ h₁ ((hEq (mem_compl_singleton_iff.mpr hs)).symm.trans hz)

end ERH
