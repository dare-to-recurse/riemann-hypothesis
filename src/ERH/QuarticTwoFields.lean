module

public import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Dihedral
public import TauCeti.NumberTheory.NumberField.SplittingField
import Mathlib.FieldTheory.AbelRuffini
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-! # The dihedral splitting field of `X⁴ - 2` and its cyclic layers -/

public noncomputable section

open IntermediateField Polynomial TauCeti

namespace ERH

/-- The rational polynomial defining the quartic example. -/
abbrev quarticTwo : ℚ[X] := X ^ 4 - 2

/-- The splitting field of `X⁴ - 2`. -/
abbrev QuarticTwoSplittingField := quarticTwo.SplittingField

instance quarticTwoSplittingField_isGalois : IsGalois ℚ QuarticTwoSplittingField :=
  IsGalois.of_separable_splitting_field irreducible_X_pow_four_sub_two.separable

/-- The actual automorphism group of the splitting field is dihedral of order eight. -/
theorem nonempty_quarticTwoGaloisEquivDihedral :
    Nonempty (Gal(QuarticTwoSplittingField/ℚ) ≃* DihedralGroup 4) := by
  let hs : Fact ((quarticTwo.map (algebraMap ℚ QuarticTwoSplittingField)).Splits) :=
    ⟨SplittingField.splits quarticTwo⟩
  let h := hasGaloisLabel_X_pow_four_sub_two
  obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin h.separable (SplittingField.splits quarticTwo)
  let e := e₀.trans (finCongr h.natDegree_eq)
  have he := h.transitiveGroupLabel e
  obtain ⟨d⟩ := he.nonempty_mulEquiv_dihedralGroup_four_two
  let a := MonoidHom.ofInjective (Gal.galActionHom_injective quarticTwo QuarticTwoSplittingField)
  exact ⟨(a.trans (e.permCongrHom.subgroupMap _)).trans d⟩

/-- The splitting field of `X⁴ - 2` has degree eight over `ℚ`. -/
theorem finrank_quarticTwoSplittingField : Module.finrank ℚ QuarticTwoSplittingField = 8 := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact natCard_gal_X_pow_four_sub_two

private theorem splits_quarticTwo_gaussian : (X ^ 2 + 1 : QuarticTwoSplittingField[X]).Splits := by
  have hquartic : ((X ^ 4 - C (2 : ℚ)).map (algebraMap ℚ QuarticTwoSplittingField)).Splits := by
    simpa [quarticTwo, map_ofNat] using SplittingField.splits quarticTwo
  have hfour : (X ^ 4 - 1 : QuarticTwoSplittingField[X]).Splits := by
    simpa using splits_X_pow_sub_one_of_X_pow_sub_C (algebraMap ℚ QuarticTwoSplittingField)
      4 (by norm_num) hquartic
  have hn : (X ^ 4 - 1 : QuarticTwoSplittingField[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 1
  exact hfour.of_dvd hn ⟨X ^ 2 - 1, by ring⟩

private theorem degree_gaussianPolynomial : (X ^ 2 + 1 : QuarticTwoSplittingField[X]).degree ≠ 0 := by
  have hd : (X ^ 2 + 1 : QuarticTwoSplittingField[X]).degree = 2 := by compute_degree!
  rw [hd]
  norm_num

/-- A square root of `-1` in the chosen splitting field. -/
noncomputable def quarticTwoGaussianGenerator : QuarticTwoSplittingField :=
  rootOfSplits splits_quarticTwo_gaussian degree_gaussianPolynomial

theorem quarticTwoGaussianGenerator_sq : quarticTwoGaussianGenerator ^ 2 = -1 := by
  have h := eval_rootOfSplits splits_quarticTwo_gaussian degree_gaussianPolynomial
  exact eq_neg_of_add_eq_zero_left (by simpa [quarticTwoGaussianGenerator] using h)

/-- The actual intermediate field `ℚ(i)`, with `i² = -1`. -/
noncomputable def quarticTwoGaussianField : IntermediateField ℚ QuarticTwoSplittingField :=
  ℚ⟮quarticTwoGaussianGenerator⟯

/-- The Gaussian subfield has degree two over `ℚ`. -/
theorem finrank_quarticTwoGaussianField : Module.finrank ℚ quarticTwoGaussianField = 2 := by
  have heval : aeval quarticTwoGaussianGenerator (X ^ 2 + 1 : ℚ[X]) = 0 := by
    simp [quarticTwoGaussianGenerator_sq]
  have hmin := minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_add_one ℚ) heval
    (by monicity!)
  rw [quarticTwoGaussianField, adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← hmin]
  compute_degree!

instance quarticTwoGaussianField_isGalois : IsGalois ℚ quarticTwoGaussianField := by
  let h : Algebra.IsQuadraticExtension ℚ quarticTwoGaussianField := ⟨finrank_quarticTwoGaussianField⟩
  infer_instance

/-- The splitting field has relative degree four over its Gaussian subfield. -/
theorem finrank_over_quarticTwoGaussianField :
    Module.finrank quarticTwoGaussianField QuarticTwoSplittingField = 4 := by
  have h := Module.finrank_mul_finrank ℚ quarticTwoGaussianField QuarticTwoSplittingField
  rw [finrank_quarticTwoGaussianField, finrank_quarticTwoSplittingField] at h
  omega

private theorem degree_map_quarticTwo_ne_zero :
    (quarticTwo.map (algebraMap ℚ QuarticTwoSplittingField)).degree ≠ 0 := by
  rw [degree_map, degree_eq_natDegree irreducible_X_pow_four_sub_two.ne_zero,
    hasGaloisLabel_X_pow_four_sub_two.natDegree_eq]
  norm_num

/-- A fourth root of two in the chosen splitting field. -/
noncomputable def quarticTwoFourthRoot : QuarticTwoSplittingField :=
  rootOfSplits (SplittingField.splits quarticTwo) degree_map_quarticTwo_ne_zero

theorem quarticTwoFourthRoot_pow_four : quarticTwoFourthRoot ^ 4 = 2 := by
  have h := eval_rootOfSplits (SplittingField.splits quarticTwo) degree_map_quarticTwo_ne_zero
  simpa [quarticTwoFourthRoot, quarticTwo, eval_map, eval₂_ofNat, sub_eq_zero] using h

private def gaussianUnit : quarticTwoGaussianField :=
  ⟨quarticTwoGaussianGenerator, IntermediateField.mem_adjoin_simple_self _ _⟩

private theorem isPrimitiveRoot_gaussianUnit : IsPrimitiveRoot gaussianUnit 4 :=
  isPrimitiveRoot_four_of_sq_eq_neg_one (Subtype.ext quarticTwoGaussianGenerator_sq)

/-- All roots of `X⁴ - 2` are obtained by multiplying the chosen root by fourth roots of unity
in the Gaussian base. Thus that root generates the entire relative extension. -/
theorem quarticTwoGaussianField_adjoin_fourthRoot :
    quarticTwoGaussianField⟮quarticTwoFourthRoot⟯ = ⊤ := by
  let A := quarticTwoGaussianField⟮quarticTwoFourthRoot⟯
  have hi := isPrimitiveRoot_gaussianUnit.map_of_injective
    (algebraMap quarticTwoGaussianField QuarticTwoSplittingField).injective
  have ha : quarticTwoFourthRoot ≠ 0 := by
    intro h
    have ha := quarticTwoFourthRoot_pow_four
    rw [h] at ha
    norm_num at ha
  have hle : (⊤ : Subalgebra ℚ QuarticTwoSplittingField) ≤ A.toSubalgebra.restrictScalars ℚ := by
    rw [← IsSplittingField.adjoin_rootSet QuarticTwoSplittingField quarticTwo, Algebra.adjoin_le_iff]
    intro x hx
    have hxpow : x ^ 4 = 2 := by
      simpa [quarticTwo, aeval_def, eval₂_ofNat, sub_eq_zero] using (Polynomial.mem_rootSet.mp hx).2
    obtain ⟨m, _, hm⟩ := hi.eq_pow_of_pow_eq_one (ξ := x / quarticTwoFourthRoot) (by
      rw [div_pow, hxpow, quarticTwoFourthRoot_pow_four]
      norm_num)
    have hxmul := (div_eq_iff ha).mp hm.symm
    rw [hxmul]
    exact A.mul_mem (pow_mem (A.algebraMap_mem gaussianUnit) m)
      (IntermediateField.mem_adjoin_simple_self _ _)
  exact eq_top_iff.mpr fun x _ ↦ hle
    (show x ∈ (⊤ : Subalgebra ℚ QuarticTwoSplittingField) from Algebra.mem_top)

/-- Over its Gaussian base the splitting field is a cyclic quartic Kummer extension. -/
theorem quarticTwoSplittingField_isCyclic_over_gaussian :
    IsCyclic Gal(QuarticTwoSplittingField/quarticTwoGaussianField) :=
  isCyclic_of_pow_eq_of_adjoin_eq_top isPrimitiveRoot_gaussianUnit
    (show quarticTwoFourthRoot ^ 4 = algebraMap quarticTwoGaussianField _ 2 by
      rw [map_ofNat]
      exact quarticTwoFourthRoot_pow_four)
    quarticTwoGaussianField_adjoin_fourthRoot

/-- The quadratic refinement of the cyclic quartic extension is `ℚ(i, √2)`. -/
noncomputable def quarticTwoQuadraticField :
    IntermediateField quarticTwoGaussianField QuarticTwoSplittingField :=
  quarticTwoGaussianField⟮quarticTwoFourthRoot ^ 2⟯

private theorem finrank_quarticTwoQuadraticField_le :
    Module.finrank quarticTwoGaussianField quarticTwoQuadraticField ≤ 2 := by
  rw [quarticTwoQuadraticField, adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
  let p : (quarticTwoGaussianField)[X] := X ^ 2 - C 2
  have hp : aeval (quarticTwoFourthRoot ^ 2) p = 0 := by
    rw [show p = X ^ 2 - C 2 from rfl, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, ← pow_mul]
    exact sub_eq_zero.mpr quarticTwoFourthRoot_pow_four
  simpa [p] using natDegree_le_of_dvd (minpoly.dvd _ _ hp)
    (show p ≠ 0 from X_pow_sub_C_ne_zero (by decide) 2)

private theorem finrank_over_quarticTwoQuadraticField_le :
    Module.finrank quarticTwoQuadraticField QuarticTwoSplittingField ≤ 2 := by
  let a : quarticTwoQuadraticField := ⟨quarticTwoFourthRoot ^ 2, mem_adjoin_simple_self _ _⟩
  let p : (quarticTwoQuadraticField)[X] := X ^ 2 - C a
  have hp : aeval quarticTwoFourthRoot p = 0 := by simp [p, a]
  have ht : quarticTwoQuadraticField⟮quarticTwoFourthRoot⟯ = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top quarticTwoGaussianField quarticTwoGaussianField_adjoin_fourthRoot
  rw [← finrank_top', ← ht, adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
  simpa [p] using natDegree_le_of_dvd (minpoly.dvd _ _ hp)
    (show p ≠ 0 from X_pow_sub_C_ne_zero (by decide) a)

/-- Both relative degrees of the quadratic refinement are two. -/
theorem finranks_quarticTwoQuadraticField :
    Module.finrank quarticTwoGaussianField quarticTwoQuadraticField = 2 ∧
      Module.finrank quarticTwoQuadraticField QuarticTwoSplittingField = 2 := by
  have h := Module.finrank_mul_finrank quarticTwoGaussianField quarticTwoQuadraticField
    QuarticTwoSplittingField
  rw [finrank_over_quarticTwoGaussianField] at h
  have hl := finrank_quarticTwoQuadraticField_le
  have hr := finrank_over_quarticTwoQuadraticField_le
  constructor <;> nlinarith

instance quarticTwoQuadraticField_isGalois :
    IsGalois quarticTwoGaussianField quarticTwoQuadraticField := by
  let h : Algebra.IsQuadraticExtension quarticTwoGaussianField quarticTwoQuadraticField :=
    ⟨finranks_quarticTwoQuadraticField.1⟩
  infer_instance

instance quarticTwoSplittingField_isGalois_over_quadratic :
    IsGalois quarticTwoQuadraticField QuarticTwoSplittingField := by
  let h : Algebra.IsQuadraticExtension quarticTwoQuadraticField QuarticTwoSplittingField :=
    ⟨finranks_quarticTwoQuadraticField.2⟩
  infer_instance

end ERH
