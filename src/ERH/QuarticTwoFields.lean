module

public import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Dihedral
public import TauCeti.NumberTheory.NumberField.SplittingField
import Mathlib.FieldTheory.AbelRuffini
import TauCeti.Algebra.Polynomial.XPow.SubC

/-! # The dihedral splitting field of `X⁴ - 2` and its Gaussian subfield -/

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

end ERH
