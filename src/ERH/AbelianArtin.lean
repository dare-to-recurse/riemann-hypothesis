module

public import ERH.FiniteOrderHecke
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-! # Primitive Hecke characters of a finite abelian extension -/

public noncomputable section

open IsDedekindDomain Ideal NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField IsMulCommutative AdicCompletionExtension Pointwise

namespace ERH

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- The ray class character obtained by pulling a Galois character back along arithmetic
reciprocity at the conductor of the extension. -/
def artinRayClassCharacter (ψ : Gal(L/K) →* ℂˣ) :
    RayClassCharacter (abelianConductor K L) :=
  ψ.comp (rayClassArtinMap _ (isAdmissibleModulus_abelianConductor K L))

/-- The idèle class character attached to a Galois character by arithmetic reciprocity. -/
def artinHeckeCharacter (ψ : Gal(L/K) →* ℂˣ) : HeckeCharacter K :=
  HeckeCharacter.ofRayClassCharacter _ (artinRayClassCharacter ψ)

theorem artinHeckeCharacter_apply (ψ : Gal(L/K) →* ℂˣ)
    (c : IdeleClassGroup (𝓞 K) K) :
    artinHeckeCharacter ψ c = ψ (ideleClassArtinMap K L c) := by
  rw [artinHeckeCharacter, HeckeCharacter.ofRayClassCharacter_apply, artinRayClassCharacter,
    MonoidHom.comp_apply, rayClassArtinMap_rayClassQuotient]

theorem artinHeckeCharacter_isFiniteOrder (ψ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter ψ).IsFiniteOrder :=
  HeckeCharacter.isFiniteOrder_ofRayClassCharacter _

/-- The kernel of the idèle character is the norm subgroup of the fixed field of the kernel. -/
theorem ker_artinHeckeCharacter (ψ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker =
      (ideleClassNormMap K (IntermediateField.fixedField ψ.ker)).range := by
  ext c
  rw [MonoidHom.mem_ker]
  change artinHeckeCharacter ψ c = 1 ↔ _
  rw [artinHeckeCharacter_apply]
  have h := (mem_range_ideleClassNormMap_fixedField_iff K L ψ.ker c).symm
  rwa [MonoidHom.mem_ker] at h

/-- The conductor of the Artin pullback is the conductor of the subextension cut out by the
Galois character. -/
theorem artinHeckeCharacter_conductor (ψ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter ψ).conductor (artinHeckeCharacter_isFiniteOrder ψ) =
      abelianConductor K (IntermediateField.fixedField ψ.ker) := by
  have hdiv (𝔪 : Modulus K) :
      (artinHeckeCharacter ψ).conductor (artinHeckeCharacter_isFiniteOrder ψ) ∣ 𝔪 ↔
        abelianConductor K (IntermediateField.fixedField ψ.ker) ∣ 𝔪 := by
    rw [HeckeCharacter.conductor_dvd_iff, HeckeCharacter.mem_range_ofRayClassCharacter_iff,
      ker_artinHeckeCharacter]
    exact ((isAdmissibleModulus_iff (K := K) (L := IntermediateField.fixedField ψ.ker)).symm).trans
      (isAdmissibleModulus_iff_abelianConductor_dvd 𝔪)
  exact Modulus.dvd_antisymm ((hdiv _).mpr (Modulus.dvd_refl _))
    ((hdiv _).mp (Modulus.dvd_refl _))

/-- The primitive ray character used in the relative abelian factorization. -/
abbrev primitiveArtinRayCharacter (ψ : Gal(L/K) →* ℂˣ) :=
  primitiveRayCharacter (artinHeckeCharacter ψ) (artinHeckeCharacter_isFiniteOrder ψ)

/-- Passing to the primitive ray class presentation preserves the order of an Artin
character, by surjectivity of the idèle Artin map and the ray class quotient. -/
theorem orderOf_primitiveArtinRayCharacter (ψ : Gal(L/K) →* ℂˣ) :
    orderOf (primitiveArtinRayCharacter ψ) = orderOf ψ := by
  let χ := artinHeckeCharacter ψ
  have hχ := artinHeckeCharacter_isFiniteOrder ψ
  let η := primitiveArtinRayCharacter ψ
  have hvalue (c : IdeleClassGroup (𝓞 K) K) :
      η (rayClassQuotient (χ.conductor hχ) c) = ψ (ideleClassArtinMap K L c) := by
    have h := DFunLike.congr_fun (ofRayClassCharacter_primitiveRayCharacter χ hχ) c
    rw [HeckeCharacter.ofRayClassCharacter_apply] at h
    exact h.trans (artinHeckeCharacter_apply ψ c)
  have hpow (n : ℕ) : η ^ n = 1 ↔ ψ ^ n = 1 := by
    constructor
    · intro h
      apply DFunLike.ext
      intro g
      obtain ⟨c, rfl⟩ := ideleClassArtinMap_surjective (K := K) (L := L) g
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, hvalue] using
        DFunLike.congr_fun h (rayClassQuotient (χ.conductor hχ) c)
    · intro h
      apply DFunLike.ext
      intro a
      obtain ⟨c, rfl⟩ := rayClassQuotient_surjective (χ.conductor hχ) a
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, hvalue] using
        DFunLike.congr_fun h (ideleClassArtinMap K L c)
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((hpow _).mpr (pow_orderOf_eq_one ψ))
  · exact orderOf_dvd_of_pow_eq_one ((hpow _).mp (pow_orderOf_eq_one η))

open IntermediateField Classical in
/-- At a finite prime of an abelian extension, the primitive Artin weight is zero if the
character is nontrivial on inertia and its arithmetic Frobenius value otherwise. -/
theorem primitiveRayCharacter_artin_weight (ψ : Gal(L/K) →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver v.asIdeal] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q.asIdeal) :
    (primitiveArtinRayCharacter ψ).toMultiplicativeIdealWeight v.asIdeal =
      if Q.asIdeal.inertia Gal(L/K) ≤ ψ.ker then (ψ σ : ℂ) else 0 := by
  classical
  let E := fixedField ψ.ker
  let P := HeightOneSpectrum.under (𝓞 E) Q
  have : Q.asIdeal.LiesOver P.asIdeal := inferInstance
  have : P.asIdeal.LiesOver v.asIdeal := ⟨by
    change v.asIdeal = (Q.asIdeal.under (𝓞 E)).under (𝓞 K)
    rw [Ideal.under_under, Q.asIdeal.over_def v.asIdeal]⟩
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E
  have hr : r.ker = ψ.ker :=
    E.restrictNormalHom_ker.trans (fixingSubgroup_fixedField ψ.ker)
  have : IsGaloisGroup E.fixingSubgroup E L := IsGaloisGroup.intermediateField Gal(L/K) K L E
  have : IsGaloisGroup E.fixingSubgroup (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing E.fixingSubgroup (𝓞 E) (𝓞 L) E L
  have hmap : (Q.asIdeal.inertia Gal(L/K)).map r = P.asIdeal.inertia Gal(E/K) :=
    Ideal.map_inertia_of_surjective r E.fixingSubgroup P.asIdeal Q.asIdeal
      (AlgEquiv.restrictNormalHom_surjective L) E.restrictNormalHom_ker.ge
      algebraMap_restrictNormal_smul
  have hur : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal ↔ Q.asIdeal.inertia Gal(L/K) ≤ ψ.ker := by
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, ← hmap, Subgroup.map_eq_bot_iff, hr]
  have hCond :
      v ∉ ((artinHeckeCharacter ψ).conductor (artinHeckeCharacter_isFiniteOrder ψ)).support ↔
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
    rw [artinHeckeCharacter_conductor, Modulus.mem_support_iff_exponent_ne_zero,
      not_not, exponent_abelianConductor v P, conductorExponent_eq_zero_iff,
      TauCeti.isUnramified_iff_ramificationIndex_eq_one, HeightOneSpectrum.ramificationIndex_adicCompletion,
      Ideal.ramificationIdx_eq_one_iff]
  split_ifs with hI
  · have hu := hur.mpr hI
    have : Algebra.IsUnramifiedAt (𝓞 K) (Q.asIdeal.under (𝓞 E)) := hu
    obtain ⟨π, hπ, hπc⟩ := exists_isUniformizer_primeIdeleClass_eq K v
    unfold primitiveArtinRayCharacter
    rw [primitiveRayCharacter_weight_of_notMem_support _ _ (hCond.mpr hu) hπ,
      HeckeCharacter.finiteComponent_apply, ← hπc, artinHeckeCharacter_apply]
    have hA : r (ideleClassArtinMap K L (primeIdeleClass K v)) = r σ := by
      change (ideleClassArtinMap K L (primeIdeleClass K v)).restrictNormal E =
        σ.restrictNormal E
      rw [restrictNormal_ideleClassArtinMap]
      exact isArithFrobAt_eq_of_isUnramifiedAt
        (ideleClassArtinMap_isArithFrobAt E v (Q.asIdeal.under (𝓞 E))) (hσ.restrictNormal (M := E))
    have hM : (ideleClassArtinMap K L (primeIdeleClass K v)) * σ⁻¹ ∈ ψ.ker := by
      rw [← hr, MonoidHom.mem_ker, map_mul, map_inv, hA, mul_inv_cancel]
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hM
    exact congrArg (fun t : ℂˣ ↦ (t : ℂ)) hM
  · apply RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
    exact fun h ↦ hI (hur.mp (hCond.mp (Ideal.isPrimeTo_asIdeal_iff.mp h)))

end ERH
