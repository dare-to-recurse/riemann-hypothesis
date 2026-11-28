module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

/-! # Pointwise statement of the Extended Riemann Hypothesis -/

@[expose] public section

namespace ERH

/-- Every zero of the continued Dedekind zeta function of `K` in the open critical strip
has real part `1 / 2`. -/
def DedekindZetaZerosOnLine (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 → s.re = 1 / 2

end ERH
