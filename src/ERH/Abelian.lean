module

public import ERH.Statements
public import Mathlib.FieldTheory.Galois.Abelian
import ERH.CyclotomicSubfields
import ERH.DedekindZeta
import ERH.Specification
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

/-! # Extended Riemann Hypothesis for finite abelian extensions of the rational field -/

public section

open TauCeti.LFunctions

namespace ERH

/-- The Dedekind zeta of every finite abelian extension of `ℚ` satisfies pointwise ERH.
Kronecker–Weber supplies a cyclotomic presentation of the field's image. -/
theorem dedekindZetaZerosOnLine_of_isAbelianGalois (K : Type*) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1 / 2 := by
  -- The pinned Kronecker–Weber theorem expects a field in universe zero.
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃ₐ[ℚ] K := Shrink.algEquiv ℚ K
  have : NumberField (Shrink.{0} K) :=
    NumberField.of_ringEquiv K (Shrink.{0} K) e.symm.toRingEquiv
  have : IsAbelianGalois ℚ (Shrink.{0} K) := IsAbelianGalois.of_algHom e.toAlgHom
  obtain ⟨n, hn, ⟨f⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber (Shrink.{0} K)
  have : NeZero n := ⟨hn⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let eImage : Shrink.{0} K ≃ₐ[ℚ] f.fieldRange :=
    AlgEquiv.ofBijective f.rangeRestrict ⟨f.rangeRestrict.injective, f.rangeRestrict_surjective⟩
  rw [dedekindZetaC_eq_of_algEquiv (e.symm.trans eImage)]
  exact dedekindZetaZerosOnLine_of_cyclotomic_subfield n (CyclotomicField n ℚ) f.fieldRange

/-- The Formal Conjectures statement of ERH holds for every finite abelian extension of `ℚ`. -/
theorem extendedRiemannHypothesis_of_isAbelianGalois (K : Type*) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : ExtendedRiemannHypothesis K :=
  (extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine K).mpr
    (dedekindZetaZerosOnLine_of_isAbelianGalois K)

end ERH
