import ERH.CyclicClassField
import TauCeti.NumberTheory.LFunctions.Hecke.ModFour

noncomputable section

open NumberField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField

namespace ERH

open TauCeti.LFunctions

private theorem hecke_one_finite_order (K : Type) [Field K] [NumberField K] :
    (1 : HeckeCharacter K).IsFiniteOrder :=
  (HeckeCharacter.isFiniteOrder_iff _).mpr ⟨1, by decide, by simp⟩

example : Module.finrank ℚ (heckeClassField 1 (hecke_one_finite_order ℚ)) = 1 := by
  rw [← IsGalois.card_aut_eq_finrank,
    Nat.card_congr (heckeClassFieldGaloisEquiv _ (hecke_one_finite_order ℚ)).toEquiv,
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, inferInstance⟩
  rintro ⟨_, c, rfl⟩ ⟨_, d, rfl⟩
  apply Subtype.ext
  rfl

example : abelianConductor ℚ (heckeClassField 1 (hecke_one_finite_order ℚ)) = Modulus.one ℚ := by
  rw [abelianConductor_heckeClassField, HeckeCharacter.conductor_one]

private theorem modFour_dvd_modTwelve :
    ratModulus 4 four_ne_zero ∣ ratModulus 12 (by decide) :=
  ratModulus_dvd_ratModulus_iff.mpr (by decide)

private def inflatedModFour : RayClassCharacter (ratModulus 12 (by decide)) :=
  ratModFourChar.induced modFour_dvd_modTwelve

example : ¬Function.Injective inflatedModFour := by
  let u : (ZMod 12)ˣ := ZMod.unitOfCoprime 5 (by decide)
  let e := ratModulusEquivZMod 12 (by decide)
  let c := e.symm u
  have hc : classMap modFour_dvd_modTwelve c = 1 := by
    apply (ratModulusEquivZMod 4 four_ne_zero).injective
    rw [map_one, ratModulusEquivZMod_classMap]
    change ZMod.unitsMap _ (e (e.symm u)) = 1
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    rw [ZMod.unitsMap_val]
    change ZMod.cast ((5 : ℕ) : ZMod 12) = 1
    rw [ZMod.cast_natCast (by decide : 4 ∣ 12)]
    decide
  intro h
  have hEq : inflatedModFour c = inflatedModFour 1 := by
    rw [inflatedModFour, RayClassCharacter.induced_apply, hc, map_one, map_one]
  have hU := congrArg e (h hEq)
  change e (e.symm u) = e 1 at hU
  rw [MulEquiv.apply_symm_apply, map_one] at hU
  have h5 : (5 : ZMod 12) = 1 := congrArg (fun t : (ZMod 12)ˣ ↦ (t : ZMod 12)) hU
  exact (by decide : (5 : ZMod 12) ≠ 1) h5

example (c : IdeleClassGroup (𝓞 ℚ) ℚ) :
    let χ := HeckeCharacter.ofRayClassCharacter _ inflatedModFour
    let hχ := HeckeCharacter.isFiniteOrder_ofRayClassCharacter inflatedModFour
    heckeClassFieldCharacter χ hχ (ideleClassArtinMap ℚ (heckeClassField χ hχ) c) =
      ratModFourChar (rayClassQuotient _ c) := by
  dsimp only
  rw [heckeClassFieldCharacter_ideleClassArtinMap, inflatedModFour,
    HeckeCharacter.ofRayClassCharacter_induced, HeckeCharacter.ofRayClassCharacter_apply]

#check @heckeClassField
#check @heckeClassFieldGaloisEquiv
#check @heckeClassFieldCharacter
#check @ker_ideleClassArtinMap_heckeClassField
#check @heckeClassFieldCharacter_injective
#check @isCyclic_heckeClassField
#check @heckeClassFieldCharacter_ideleClassArtinMap
#check @orderOf_heckeClassFieldCharacter
#check @abelianConductor_heckeClassField
#check @heckeClassField_isAdmissibleModulus
#check @primitiveRayCharacter_eq_classFieldCharacter
#check @heckeClassField_conductorExponent
#check @heckeClassField_realParity_eq_one_iff
#check @heckeClassField_finiteComponent
#check @heckeClassField_finiteComponent_uniformizer
#check @heckeClassField_infiniteComponent

#print axioms ker_ideleClassArtinMap_heckeClassField
#print axioms heckeClassFieldCharacter_injective
#print axioms isCyclic_heckeClassField
#print axioms heckeClassFieldCharacter_ideleClassArtinMap
#print axioms orderOf_heckeClassFieldCharacter
#print axioms abelianConductor_heckeClassField
#print axioms heckeClassField_isAdmissibleModulus
#print axioms primitiveRayCharacter_eq_classFieldCharacter
#print axioms heckeClassField_conductorExponent
#print axioms heckeClassField_realParity_eq_one_iff
#print axioms heckeClassField_finiteComponent
#print axioms heckeClassField_finiteComponent_uniformizer
#print axioms heckeClassField_infiniteComponent

end ERH
