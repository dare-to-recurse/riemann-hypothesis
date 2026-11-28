import ERH.FiniteOrderHecke
import TauCeti.NumberTheory.LFunctions.Hecke.ModFour

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions

noncomputable section

namespace ERH

example : FiniteOrderHeckeGRH (1 : HeckeCharacter ℚ)
    (by exact (HeckeCharacter.isFiniteOrder_iff _).mpr ⟨1, by decide, by simp⟩) ↔ DedekindZetaZerosOnLine ℚ :=
  finiteOrderHeckeGRH_one_iff ℚ _

private theorem modFour_dvd_modTwelve :
    ratModulus 4 four_ne_zero ∣ ratModulus 12 (by decide) :=
  ratModulus_dvd_ratModulus_iff.mpr (by decide)

private def inflatedModFour : RayClassCharacter (ratModulus 12 (by decide)) :=
  ratModFourChar.induced modFour_dvd_modTwelve

example : inflatedModFour ≠ 1 := by
  intro h
  apply ratModFourChar_ne_one
  apply RayClassCharacter.induced_injective modFour_dvd_modTwelve
  simpa only [inflatedModFour, map_one] using h

example : ¬inflatedModFour.IsPrimitive := by
  intro h
  have hEq := (RayClassCharacter.isPrimitive_iff inflatedModFour).mp h _
    modFour_dvd_modTwelve ratModFourChar rfl
  have hdiv : ratModulus 12 (by decide) ∣ ratModulus 4 four_ne_zero := by
    rw [← hEq]
  have hNat : 12 ∣ 4 := ratModulus_dvd_ratModulus_iff.mp hdiv
  norm_num at hNat

example :
    FiniteOrderHeckeGRH (HeckeCharacter.ofRayClassCharacter _ ratModFourChar)
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter _) ↔ TauCeti.HeckeGRH inflatedModFour := by
  exact (finiteOrderHeckeGRH_iff_rayClassCharacter _ _ inflatedModFour
    (HeckeCharacter.ofRayClassCharacter_induced modFour_dvd_modTwelve ratModFourChar)).trans
    (and_iff_right (hasHeckeContinuation_rat inflatedModFour))

#check @primitiveRayCharacter
#check @ofRayClassCharacter_primitiveRayCharacter
#check @primitiveRayCharacter_isPrimitive
#check @primitiveRayCharacter_weight_of_notMem_support
#check @primitiveRayCharacter_weight_eq_zero_iff
#check @primitiveRayCharacter_realPlace_iff
#check @deletedHeckeEulerFactor_ne_zero
#check @heckeGRH_induced_iff
#check @hasHeckeContinuation_iff_exists
#check @hasHeckeContinuation_induced_iff
#check @hasHeckeContinuation_modulus_one
#check @hasHeckeContinuation_rat
#check @finiteOrderHeckeGRH_iff_rayClassCharacter
#check @finiteOrderHeckeGRH_one_iff

#print axioms ofRayClassCharacter_primitiveRayCharacter
#print axioms primitiveRayCharacter_isPrimitive
#print axioms primitiveRayCharacter_weight_of_notMem_support
#print axioms primitiveRayCharacter_weight_eq_zero_iff
#print axioms primitiveRayCharacter_realPlace_iff
#print axioms deletedHeckeEulerFactor_ne_zero
#print axioms heckeGRH_induced_iff
#print axioms hasHeckeContinuation_iff_exists
#print axioms hasHeckeContinuation_induced_iff
#print axioms hasHeckeContinuation_modulus_one
#print axioms hasHeckeContinuation_rat
#print axioms finiteOrderHeckeGRH_iff_rayClassCharacter
#print axioms finiteOrderHeckeGRH_one_iff

end ERH
