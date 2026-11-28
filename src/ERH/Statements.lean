/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

/-!
# Statement of the Extended Riemann Hypothesis

The target `ERH.ExtendedRiemannHypothesis` and its continuation predicate `ERH.IsDedekindZeta`
are from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/6bc2f7490a49cc0258406ffb675483f4318a04b5/FormalConjectures/Millennium/RiemannHypothesis.lean#L91-L111).
`ERH.DedekindZetaZerosOnLine` specializes the strip statement to Tau Ceti's continuation.
-/

@[expose] public section

namespace ERH

/-- A continuation of the Dedekind zeta series of `K` is holomorphic off `1` and agrees with
Mathlib's Dedekind zeta series on `1 < re s`. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- Every zero of a continuation of the Dedekind zeta series in the open critical strip lies on
the critical line. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Every zero of the continued Dedekind zeta function of `K` in the open critical strip
has real part `1 / 2`. -/
def DedekindZetaZerosOnLine (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 → s.re = 1 / 2

end ERH
