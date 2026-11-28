import ERH.DedekindZeta
import ERH.Specification
import Mathlib.NumberTheory.Cyclotomic.Basic

/-! Specializations for issues #3 and #4. Run `lake env lean research/ERHFoundationChecks.lean`
from a checkout where the `ERH` library has been built. -/

open TauCeti.LFunctions

example : TauCeti.DedekindERH ℚ → ERH.DedekindZetaZerosOnLine ℚ :=
  (ERH.dedekindERH_iff_dedekindZetaZerosOnLine ℚ).mp

example : ERH.DedekindZetaZerosOnLine ℚ → TauCeti.DedekindERH ℚ :=
  (ERH.dedekindERH_iff_dedekindZetaZerosOnLine ℚ).mpr

example : ERH.ExtendedRiemannHypothesis ℚ ↔ TauCeti.DedekindERH ℚ :=
  (ERH.extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine ℚ).trans
    (ERH.dedekindERH_iff_dedekindZetaZerosOnLine ℚ).symm

example {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC (⊥ : IntermediateField ℚ ℚ) s = riemannZeta s := by
  rw [ERH.dedekindZetaC_eq_of_algEquiv (IntermediateField.botEquiv ℚ ℚ),
    dedekindZetaC_rat_eq_riemannZeta hs]

example : dedekindZetaC (⊤ : IntermediateField ℚ (CyclotomicField 3 ℚ)) =
    dedekindZetaC (CyclotomicField 3 ℚ) :=
  ERH.dedekindZetaC_eq_of_algEquiv (IntermediateField.topEquiv : _ ≃ₐ[ℚ] CyclotomicField 3 ℚ)
