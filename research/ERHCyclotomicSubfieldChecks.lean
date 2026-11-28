import ERH.CyclotomicSubfields
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-! Checks for issue #8. Run `lake env lean research/ERHCyclotomicSubfieldChecks.lean`
after building `ERH.CyclotomicSubfields`. -/

open NumberField

private abbrev Fifth := CyclotomicField 5 ℚ

local instance : IsCyclotomicExtension {5} ℚ Fifth :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

private noncomputable abbrev RealFifth : IntermediateField ℚ Fifth :=
  (maximalRealSubfield Fifth).toIntermediateField (SubfieldClass.ratCast_mem _)

example : Module.finrank ℚ RealFifth = 2 := by
  change Module.finrank ℚ (maximalRealSubfield Fifth) = 2
  simpa [Nat.totient_prime Nat.prime_five] using
    TauCeti.IsCyclotomicExtension.Rat.finrank_rat_maximalRealSubfield
    (K := Fifth) 5 (by decide)

example : ERH.DedekindZetaZerosOnLine RealFifth :=
  ERH.dedekindZetaZerosOnLine_of_cyclotomic_subfield 5 Fifth RealFifth

example : ERH.DedekindZetaZerosOnLine (⊥ : IntermediateField ℚ Fifth) :=
  ERH.dedekindZetaZerosOnLine_of_cyclotomic_subfield 5 Fifth ⊥

example : ERH.DedekindZetaZerosOnLine (⊤ : IntermediateField ℚ Fifth) :=
  ERH.dedekindZetaZerosOnLine_of_cyclotomic_subfield 5 Fifth ⊤

example {s : ℂ} (hs : 0 < s.re) : ERH.dedekindZetaLevelCorrection RealFifth 5 s ≠ 0 :=
  ERH.dedekindZetaLevelCorrection_ne_zero 5 hs
