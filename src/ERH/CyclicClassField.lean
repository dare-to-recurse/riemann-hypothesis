module

public import ERH.FiniteOrderHecke
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius

/-! # Cyclic class fields of finite-order Hecke characters -/

public noncomputable section

open IsDedekindDomain NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField AdicCompletionExtension IsMulCommutative

namespace ERH

variable {K : Type} [Field K] [NumberField K]

private theorem finite_range_ideleCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    Finite (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).range := by
  obtain ⟨𝔪, η, rfl⟩ := (HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter χ).mp hχ
  apply Set.Finite.to_subtype
  apply (Set.finite_range η).subset
  rintro z ⟨c, rfl⟩
  exact ⟨rayClassQuotient 𝔪 c, (HeckeCharacter.ofRayClassCharacter_apply η c).symm⟩

/-- The open finite-index kernel of a finite-order idèle class character. -/
def heckeKernel (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) : GlobalNormSubgroups K :=
  haveI := finite_range_ideleCharacter χ hχ
  ⟨⟨(χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker, HeckeCharacter.isOpen_ker_of_isFiniteOrder hχ⟩,
    Subgroup.finiteIndex_ker _⟩

/-- The class field cut out by a finite-order idèle class character. -/
abbrev heckeClassField (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) : Type :=
  classField K (globalClassField (heckeKernel χ hχ)).val

instance (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    IsAbelianGalois K (heckeClassField χ hχ) :=
  isAbelianGalois_classField_iff.mpr (globalClassField (heckeKernel χ hχ)).property

/-- The Artin map of the character field has the input character's kernel. -/
theorem ker_ideleClassArtinMap_heckeClassField (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    (ideleClassArtinMap K (heckeClassField χ hχ)).ker =
      (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker := by
  rw [ker_ideleClassArtinMap, ← globalNormSubgroup_eq_range_classField,
    globalClassField_normSubgroup]
  rfl

/-- The Galois group of the character field identifies with its finite image. -/
def heckeClassFieldGaloisEquiv (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    Gal(heckeClassField χ hχ/K) ≃* (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).range :=
  (QuotientGroup.quotientKerEquivOfSurjective _
    (ideleClassArtinMap_surjective (K := K) (L := heckeClassField χ hχ))).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (ker_ideleClassArtinMap_heckeClassField χ hχ)).trans
      (QuotientGroup.quotientKerEquivRange (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ)))

/-- The cyclic character is the faithful character obtained by including the image. -/
def heckeClassFieldCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    Gal(heckeClassField χ hχ/K) →* ℂˣ :=
  ((χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).range.subtype).comp
    (heckeClassFieldGaloisEquiv χ hχ).toMonoidHom

theorem heckeClassFieldCharacter_injective (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    Function.Injective (heckeClassFieldCharacter χ hχ) :=
  Subtype.val_injective.comp (heckeClassFieldGaloisEquiv χ hχ).injective

theorem isCyclic_heckeClassField (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    IsCyclic Gal(heckeClassField χ hχ/K) := by
  have := finite_range_ideleCharacter χ hχ
  exact isCyclic_of_injective (heckeClassFieldGaloisEquiv χ hχ).toMonoidHom
    (heckeClassFieldGaloisEquiv χ hχ).injective

/-- Evaluating the faithful cyclic character on the arithmetic Artin symbol recovers the input
idèle class character. -/
@[simp]
theorem heckeClassFieldCharacter_ideleClassArtinMap (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (c : IdeleClassGroup (𝓞 K) K) :
    heckeClassFieldCharacter χ hχ (ideleClassArtinMap K (heckeClassField χ hχ) c) = χ c := by
  unfold heckeClassFieldCharacter heckeClassFieldGaloisEquiv
  simp

/-- The faithful cyclic character has full order in the character group. -/
theorem orderOf_heckeClassFieldCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    orderOf (heckeClassFieldCharacter χ hχ) = Nat.card Gal(heckeClassField χ hχ/K) := by
  have := isCyclic_heckeClassField χ hχ
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Gal(heckeClassField χ hχ/K))
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    apply DFunLike.ext
    intro τ
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply,
      ← map_one (heckeClassFieldCharacter χ hχ), ← map_pow] using
      congrArg (heckeClassFieldCharacter χ hχ) (pow_card_eq_one' (x := τ))
  · have hpow := DFunLike.congr_fun (pow_orderOf_eq_one (heckeClassFieldCharacter χ hχ)) σ
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← orderOf_dvd_iff_pow_eq_one,
      orderOf_injective _ (heckeClassFieldCharacter_injective χ hχ), hσ] at hpow
    exact hpow

/-- The conductor of the cyclic extension equals the full conductor of the input character. -/
theorem abelianConductor_heckeClassField (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    abelianConductor K (heckeClassField χ hχ) = χ.conductor hχ := by
  have h {𝔪 : Modulus K} :
      abelianConductor K (heckeClassField χ hχ) ∣ 𝔪 ↔ χ.conductor hχ ∣ 𝔪 := by
    rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff,
      ← ker_ideleClassArtinMap, ker_ideleClassArtinMap_heckeClassField,
      ← HeckeCharacter.mem_range_ofRayClassCharacter_iff, ← HeckeCharacter.conductor_dvd_iff hχ]
  exact Modulus.dvd_antisymm (h.mpr (Modulus.dvd_refl _)) (h.mp (Modulus.dvd_refl _))

/-- The minimal character conductor is an admissible modulus for its class field. -/
theorem heckeClassField_isAdmissibleModulus (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    IsAdmissibleModulus K (heckeClassField χ hχ) (χ.conductor hχ) := by
  rw [← abelianConductor_heckeClassField χ hχ]
  exact isAdmissibleModulus_abelianConductor _ _

/-- The inducing Galois character gives the primitive ray class character at the conductor
of the cyclic extension. -/
theorem primitiveRayCharacter_eq_classFieldCharacter (χ : HeckeCharacter K)
    (hχ : χ.IsFiniteOrder) :
    primitiveRayCharacter χ hχ = (heckeClassFieldCharacter χ hχ).comp
      (rayClassArtinMap _ (heckeClassField_isAdmissibleModulus χ hχ)) := by
  apply DFunLike.ext
  intro c
  obtain ⟨a, rfl⟩ := rayClassQuotient_surjective (χ.conductor hχ) c
  rw [MonoidHom.comp_apply, rayClassArtinMap_rayClassQuotient,
    heckeClassFieldCharacter_ideleClassArtinMap]
  have heq := DFunLike.congr_fun (ofRayClassCharacter_primitiveRayCharacter χ hχ) a
  rwa [HeckeCharacter.ofRayClassCharacter_apply] at heq

/-- At a finite place the conductor exponent of the character equals the local conductor
exponent of the character field. This equality includes ramified primes. -/
theorem heckeClassField_conductorExponent (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 (heckeClassField χ hχ)))
    [w.asIdeal.LiesOver v.asIdeal] :
    χ.conductorExponent v =
      conductorExponent (v.adicCompletion K) (w.adicCompletion (heckeClassField χ hχ)) := by
  rw [← HeckeCharacter.exponent_conductor hχ, ← abelianConductor_heckeClassField χ hχ]
  exact exponent_abelianConductor v w

/-- At a real place a character has odd sign exactly when the character field complexifies
that place. -/
theorem heckeClassField_realParity_eq_one_iff (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (w : {w : InfinitePlace K // w.IsReal}) :
    χ.infinityType.realParity w = 1 ↔
      ¬ (w : InfinitePlace K).IsUnramifiedIn (heckeClassField χ hχ) := by
  rw [← HeckeCharacter.mem_conductor_infinitePart_iff hχ,
    ← abelianConductor_heckeClassField χ hχ]
  exact mem_infinitePart_abelianConductor_iff w

/-- The local component at any finite place is the input character evaluated through local Artin
reciprocity in the cyclic class field. -/
theorem heckeClassField_finiteComponent (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    χ.finiteComponent v x = heckeClassFieldCharacter χ hχ
      (Group.Abelianization.equivOfComm.symm (localArtinAt K (heckeClassField χ hχ) v x)) := by
  let c : IdeleClassGroup (𝓞 K) K := IdeleGroup.ofAdicCompletion (𝓞 K) K v x
  have h := globalArtinMap_local K (heckeClassField χ hχ) IsSepClosed.lift v x
  change globalArtinMap K (heckeClassField χ hχ) IsSepClosed.lift (.ofMul c) = _ at h
  rw [globalArtinMap_eq_ofMul_ideleClassArtinMap] at h
  have hArtin := congrArg (Group.Abelianization.equivOfComm.symm ∘ Additive.toMul) h
  rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  change χ c = _
  rw [← heckeClassFieldCharacter_ideleClassArtinMap χ hχ c]
  apply congrArg (heckeClassFieldCharacter χ hχ)
  simpa using hArtin

/-- At an unramified prime, the primitive weight takes its value on arithmetic Frobenius. -/
theorem heckeClassField_finiteComponent_uniformizer (χ : HeckeCharacter K)
    (hχ : χ.IsFiniteOrder) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 (heckeClassField χ hχ))) [w.asIdeal.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal] {σ : Gal(heckeClassField χ hχ/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) {π : (v.adicCompletion K)ˣ}
    (hπ : IsUniformizer (v.adicCompletion K) π) :
    χ.finiteComponent v π = heckeClassFieldCharacter χ hχ σ := by
  rw [heckeClassField_finiteComponent χ hχ v π,
    localArtinAt_uniformizer_eq_of_isArithFrobAt v w hσ hπ]
  simp

/-- The archimedean component is obtained from the same local Artin convention. -/
theorem heckeClassField_infiniteComponent (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (w : InfinitePlace K) (x : w.Completionˣ) :
    χ.infiniteComponent w x = heckeClassFieldCharacter χ hχ
      (Group.Abelianization.equivOfComm.symm (infiniteLocalArtinAt K (heckeClassField χ hχ) w x)) := by
  let c : IdeleClassGroup (𝓞 K) K := IdeleGroup.ofCompletion (𝓞 K) K w x
  have h := globalArtinMap_infiniteLocal K (heckeClassField χ hχ) IsSepClosed.lift w x
  change globalArtinMap K (heckeClassField χ hχ) IsSepClosed.lift (.ofMul c) = _ at h
  rw [globalArtinMap_eq_ofMul_ideleClassArtinMap] at h
  have hArtin := congrArg (Group.Abelianization.equivOfComm.symm ∘ Additive.toMul) h
  rw [HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]
  change χ c = _
  rw [← heckeClassFieldCharacter_ideleClassArtinMap χ hχ c]
  apply congrArg (heckeClassFieldCharacter χ hχ)
  simpa using hArtin

end ERH
