import ERH.Specification

/-! Specializations for issue #3. Run `lake env lean research/ERHFoundationChecks.lean`
from a checkout where the `ERH` library has been built. -/

example : TauCeti.DedekindERH ℚ → ERH.DedekindZetaZerosOnLine ℚ :=
  (ERH.dedekindERH_iff_dedekindZetaZerosOnLine ℚ).mp

example : ERH.DedekindZetaZerosOnLine ℚ → TauCeti.DedekindERH ℚ :=
  (ERH.dedekindERH_iff_dedekindZetaZerosOnLine ℚ).mpr
