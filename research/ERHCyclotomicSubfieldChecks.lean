import ERH.Main
import ERH.DedekindZeta
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-! Checks for issue #8. Run `lake env lean research/ERHCyclotomicSubfieldChecks.lean`
in the verification unit after building `ERH.Main`. -/

open NumberField TauCeti.LFunctions
open scoped Classical

private abbrev Fifth := CyclotomicField 5 ℚ

local instance : IsCyclotomicExtension {5} ℚ Fifth :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

local instance : IsAbelianGalois ℚ Fifth :=
  IsCyclotomicExtension.isAbelianGalois {5} ℚ Fifth

private noncomputable abbrev RealFifth : IntermediateField ℚ Fifth :=
  (maximalRealSubfield Fifth).toIntermediateField (SubfieldClass.ratCast_mem _)

example : Module.finrank ℚ RealFifth = 2 := by
  change Module.finrank ℚ (maximalRealSubfield Fifth) = 2
  simpa [Nat.totient_prime Nat.prime_five] using
    TauCeti.IsCyclotomicExtension.Rat.finrank_rat_maximalRealSubfield
    (K := Fifth) 5 (by decide)

example : ERH.ExtendedRiemannHypothesis RealFifth :=
  ERH.extendedRiemannHypothesis_of_cyclotomic_subfield 5 Fifth RealFifth

example : ERH.DedekindZetaZerosOnLine (⊥ : IntermediateField ℚ Fifth) :=
  ERH.dedekindZetaZerosOnLine_of_cyclotomic_subfield 5 Fifth ⊥

example : ERH.DedekindZetaZerosOnLine (⊤ : IntermediateField ℚ Fifth) :=
  ERH.dedekindZetaZerosOnLine_of_cyclotomic_subfield 5 Fifth ⊤

example {s : ℂ} (hs : 0 < s.re) : ERH.dedekindZetaLevelCorrection RealFifth 5 s ≠ 0 :=
  ERH.dedekindZetaLevelCorrection_ne_zero 5 hs

example {s : ℂ} (h₀ : 0 < s.re) (hs : s ≠ 1) :
    dedekindZetaC ℚ s * ERH.dedekindZetaLevelCorrection (⊥ : IntermediateField ℚ Fifth) 5 s =
      (1 : DirichletCharacter ℂ 5).LFunction s := by
  rw [← congrFun (ERH.dedekindZetaC_eq_of_algEquiv (IntermediateField.botEquiv ℚ Fifth)) s]
  simpa [Finset.filter_eq'] using ERH.dedekindZetaC_mul_levelCorrection_eq_prod_cyclotomicSubfield (n := 5)
    (⊥ : IntermediateField ℚ Fifth) h₀ hs

example {s : ℂ} (h₀ : 0 < s.re) (hs : s ≠ 1) :
    dedekindZetaC Fifth s * ERH.dedekindZetaLevelCorrection (⊤ : IntermediateField ℚ Fifth) 5 s =
      ∏ χ : DirichletCharacter ℂ 5, χ.LFunction s := by
  rw [← congrFun (ERH.dedekindZetaC_eq_of_algEquiv (IntermediateField.topEquiv
    (F := ℚ) (E := Fifth))) s]
  simpa using ERH.dedekindZetaC_mul_levelCorrection_eq_prod_cyclotomicSubfield (n := 5)
    (⊤ : IntermediateField ℚ Fifth) h₀ hs
