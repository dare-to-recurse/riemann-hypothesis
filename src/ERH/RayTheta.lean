module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta
public import TauCeti.NumberTheory.LFunctions.Theta.UnitCone

/-! # Ray ideal coefficients in the weighted Hecke theta integral -/

public noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField

namespace ERH

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The finite and harmonic factors at a nonzero algebraic integer leave its ray ideal
weight times the product of the archimedean absolute values to the local harmonic degrees. -/
theorem rayClass_finiteCharacterField_mul_harmonicFactor
    (η : RayClassCharacter 𝔪) (a : 𝓞 K) (ha : a ≠ 0) :
    let χ := Grossencharacter.ofRayClassCharacter η
    χ.finiteCharacterField (a : K) * χ.harmonicFactor (mixedEmbedding K (a : K)) =
      η.toUnitaryIdealWeight.val (Ideal.span {a}) *
        ((∏ w : InfinitePlace K,
          normAtPlace w (mixedEmbedding K (a : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) := by
  let χ := Grossencharacter.ofRayClassCharacter η
  change χ.finiteCharacterField _ * χ.harmonicFactor _ = _
  let x : Kˣ := Units.mk0 (algebraMap (𝓞 K) K a)
    (fun h ↦ ha (FaithfulSMul.algebraMap_injective (𝓞 K) K (h.trans (map_zero _).symm)))
  have hx : algebraMap (𝓞 K) K a = x := rfl
  have hu : χ.toHeckeCharacter.unitaryPart = χ.toHeckeCharacter :=
    (HeckeCharacter.unitaryPart_eq_self_iff _).mpr <| by
      change (Grossencharacter.ofRayClassCharacter η).toHeckeCharacter.shift = 0
      rw [Grossencharacter.toHeckeCharacter_ofRayClassCharacter]
      exact HeckeCharacter.shift_ofRayClassCharacter η
  have hshift : χ.idealShift = 0 := Grossencharacter.idealShift_ofRayClassCharacter η
  have hsign := χ.prod_unitaryPart_infiniteComponent_mul_harmonicFactor x
  rw [hu, ← Units.coe_prod, ← χ.archimedeanValue_apply, ← hx] at hsign
  change χ.finiteCharacterField (algebraMap (𝓞 K) K a) * χ.harmonicFactor _ = _
  rw [χ.finiteCharacterField_algebraMap, χ.finiteCharacter_apply_of_algebraMap_eq hx,
    hshift, ofReal_zero, cpow_zero, mul_one, mul_assoc, hsign]
  rw [show χ.unitaryWeight = η.toUnitaryIdealWeight from
    Grossencharacter.unitaryWeight_ofRayClassCharacter η]

/-- The same cancellation with the primitive finite character used by `heckeTheta`. -/
theorem rayClass_primitive_finiteCharacterField_mul_harmonicFactor
    (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) (a : 𝓞 K) (ha : a ≠ 0) :
    let χ := Grossencharacter.ofRayClassCharacter η
    χ.primitive.finiteCharacterField (a : K) * χ.harmonicFactor (mixedEmbedding K (a : K)) =
      η.toUnitaryIdealWeight.val (Ideal.span {a}) *
        ((∏ w : InfinitePlace K,
          normAtPlace w (mixedEmbedding K (a : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) := by
  let χ := Grossencharacter.ofRayClassCharacter η
  change χ.primitive.finiteCharacterField _ * χ.harmonicFactor _ = _
  have hcond : χ.conductor = 𝔪 :=
    (Grossencharacter.conductor_ofRayClassCharacter η).trans
      ((RayClassCharacter.isPrimitive_iff_conductor_eq η).mp hη)
  rw [Grossencharacter.finiteCharacterField_congr χ.toHeckeCharacter_primitive
    (congrArg Modulus.finitePart hcond)]
  exact rayClass_finiteCharacterField_mul_harmonicFactor η a ha

/-- The full-space integral of one weighted theta summand contributes the principal ideal
weight, the archimedean gamma factors, and the inverse power of the mixed norm. -/
theorem rayClass_integral_weighted_thetaSummand
    (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) (a : 𝓞 K) (ha : a ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    let χ := Grossencharacter.ofRayClassCharacter η
    let x := mixedEmbedding K (a : K)
    (∫ y, (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) *
      (χ.primitive.finiteCharacterField (a : K) * χ.harmonicFactor x * archGaussian y x)
      ∂archHaar K) =
      η.toUnitaryIdealWeight.val (Ideal.span {a}) *
        (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  let χ := Grossencharacter.ofRayClassCharacter η
  let x := mixedEmbedding K (a : K)
  let d : ℝ := ∏ w : InfinitePlace K, normAtPlace w x ^ χ.harmonicExponent w
  let W := η.toUnitaryIdealWeight.val (Ideal.span {a})
  have haK : (a : K) ≠ 0 :=
    fun h ↦ ha (FaithfulSMul.algebraMap_injective (𝓞 K) K (h.trans (map_zero _).symm))
  have hd : (d : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    exact Finset.prod_pos fun w _ ↦ pow_pos (by
      rw [show normAtPlace w x = w (a : K) from normAtPlace_apply _ _]
      exact InfinitePlace.pos_iff.mpr haK) _
  have hs' (w : InfinitePlace K) : 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w :=
    add_pos_of_pos_of_nonneg (mul_pos (by
      exact_mod_cast (InfinitePlace.mult_pos (w := w))) hs) (Nat.cast_nonneg _)
  have hsign : χ.primitive.finiteCharacterField (a : K) * χ.harmonicFactor x = W * (d : ℂ) :=
    rayClass_primitive_finiteCharacterField_mul_harmonicFactor η hη a ha
  change (∫ y, _ * _ * (χ.primitive.finiteCharacterField (a : K) * χ.harmonicFactor x * _)
    ∂archHaar K) = _
  rw [hsign]
  have heq : (fun y : realSpace K ↦
      (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) * (W * (d : ℂ) * archGaussian y x)) =
      fun y ↦ (W * (d : ℂ)) *
        (archGaussian y x * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2)) := by
    funext y
    ring
  rw [heq]
  rw [integral_const_mul, χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow x hs']
  change W * (d : ℂ) * (_ * (d : ℂ)⁻¹ * _) = W * _ * _
  field_simp
  simp only [mul_comm s]
  rfl

/-- When an integral generator spans a product, its integrated ray theta summand splits
into the two ideal weights and the archimedean gamma factor. -/
theorem rayClass_integral_weighted_thetaSummand_of_span_eq_mul
    (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) (a : 𝓞 K) (ha : a ≠ 0)
    (A B : Ideal (𝓞 K)) (hspan : Ideal.span {a} = A * B) {s : ℂ} (hs : 0 < s.re) :
    let χ := Grossencharacter.ofRayClassCharacter η
    let x := mixedEmbedding K (a : K)
    (∫ y, (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) *
      (χ.primitive.finiteCharacterField (a : K) * χ.harmonicFactor x * archGaussian y x)
      ∂archHaar K) =
      (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (η.toUnitaryIdealWeight.val A * (Ideal.absNorm A : ℂ) ^ (-s)) *
        (η.toUnitaryIdealWeight.val B * (Ideal.absNorm B : ℂ) ^ (-s)) := by
  let χ := Grossencharacter.ofRayClassCharacter η
  let x := mixedEmbedding K (a : K)
  change (∫ y, (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) *
    (χ.primitive.finiteCharacterField (a : K) * χ.harmonicFactor x * archGaussian y x)
    ∂archHaar K) = _
  have hnorm : mixedEmbedding.norm x = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
    change mixedEmbedding.norm (mixedEmbedding K (a : K)) = _
    rw [norm_eq_norm, Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast,
      Int.cast_abs, Algebra.coe_norm_int]
  rw [rayClass_integral_weighted_thetaSummand η hη a ha hs, hnorm, hspan, map_mul, map_mul,
    Nat.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (show 0 ≤ (Ideal.absNorm A : ℝ) by positivity)]
  push_cast
  ring

/-- A term of the centered twisted theta series, including the Mellin and archimedean weights. -/
@[expose] def weightedThetaSummand (χ : Grossencharacter K 𝔪) (s : ℂ) (a : K) (y : realSpace K) : ℂ :=
  (archNorm y : ℂ) ^ (s / 2) * (χ.archWeight y : ℂ) *
    (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
      archGaussian y (mixedEmbedding K a))

/-- Moving a unit from the lattice argument to the archimedean parameter preserves the summand. -/
theorem weightedThetaSummand_unit_mul (χ : Grossencharacter K 𝔪)
    (s : ℂ) (a : K) (y : realSpace K) (u : (𝓞 K)ˣ) :
    weightedThetaSummand χ s ((u : K) * a) y =
      weightedThetaSummand χ s a (unitScale u y) := by
  have hu : χ.primitive.finiteCharacterField (u : K) *
      χ.harmonicFactor (mixedEmbedding K (u : K)) =
      ((∏ w : InfinitePlace K,
        normAtPlace w (mixedEmbedding K (u : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) := by
    rw [Grossencharacter.finiteCharacterField_algebraMap,
      ← Grossencharacter.harmonicFactor_congr χ.toHeckeCharacter_primitive,
      χ.primitive.finiteCharacter_mul_harmonicFactor_unit u]
    simp_rw [Grossencharacter.harmonicExponent_congr χ.toHeckeCharacter_primitive]
  have hmul : χ.primitive.finiteCharacterField ((u : K) * a) =
      χ.primitive.finiteCharacterField (u : K) * χ.primitive.finiteCharacterField a := by
    have hcoe : (u : K) = ((unitsToPrimeToSubgroup χ.conductor u : Kˣ) : K) := by simp
    rw [hcoe, Grossencharacter.finiteCharacterField_coe_mul,
      Grossencharacter.finiteCharacterField_coe]
  have hGaussian : archGaussian y (mixedEmbedding K ((u : K) * a)) =
      archGaussian (unitScale u y) (mixedEmbedding K a) := by
    rw [map_mul, ← unitSMul_smul, archGaussian_unit_smul]
  simp only [weightedThetaSummand, hmul, archNorm_unitScale, χ.archWeight_unitScale,
    Complex.ofReal_mul, map_mul, χ.harmonicFactor_mul]
  rw [map_mul] at hGaussian
  rw [← hu, hGaussian]
  ring

/-- Each nonzero argument gives an integrable theta summand over the full archimedean space. -/
theorem integrable_weightedThetaSummand (χ : Grossencharacter K 𝔪) {s : ℂ} (hs : 0 < s.re)
    {a : K} (ha : a ≠ 0) : Integrable (weightedThetaSummand χ s a) (archHaar K) := by
  have hx : mixedEmbedding.norm (mixedEmbedding K a) ≠ 0 :=
    mixedEmbedding.norm_ne_zero_iff.mpr fun w ↦ by
      rw [normAtPlace_apply]
      exact (InfinitePlace.pos_iff.mpr ha).ne'
  have hs' (w : InfinitePlace K) : 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w :=
    add_pos_of_pos_of_nonneg (mul_pos (by
      exact_mod_cast (InfinitePlace.mult_pos (w := w))) hs) (Nat.cast_nonneg _)
  have hint := (χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow hx hs').const_mul
    (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a))
  refine hint.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [weightedThetaSummand]
  ring

/-- The integrals on a unit orbit sum to the torsion order times the full-space integral. -/
theorem tsum_unit_setIntegral_weightedThetaSummand
    (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {s : ℂ} (hs : 0 < s.re) {a : K} (ha : a ≠ 0) :
    (∑' u : (𝓞 K)ˣ, ∫ y in unitCone D, weightedThetaSummand χ s ((u : K) * a) y
      ∂archHaar K) =
    (Units.torsionOrder K : ℂ) * ∫ y, weightedThetaSummand χ s a y ∂archHaar K := by
  simp_rw [weightedThetaSummand_unit_mul]
  rw [← torsionOrder_smul_integral_archHaar_eq_tsum_unitCone hD
    (integrable_weightedThetaSummand χ hs ha), nsmul_eq_mul]

/-- If `a` generates `A * B`, its unit orbit contributes the product of the two ray ideal
coefficients, times the gamma factors and the torsion order. -/
theorem rayClass_tsum_unit_setIntegral_weightedThetaSummand
    (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 0 < s.re)
    (a : 𝓞 K) (ha : a ≠ 0) (A B : Ideal (𝓞 K)) (hspan : Ideal.span {a} = A * B) :
    let χ := Grossencharacter.ofRayClassCharacter η
    (∑' u : (𝓞 K)ˣ, ∫ y in unitCone D, weightedThetaSummand χ s ((u : K) * (a : K)) y
      ∂archHaar K) =
    (Units.torsionOrder K : ℂ) *
      ((∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (η.toUnitaryIdealWeight.val A * (Ideal.absNorm A : ℂ) ^ (-s)) *
        (η.toUnitaryIdealWeight.val B * (Ideal.absNorm B : ℂ) ^ (-s))) := by
  have haK : (a : K) ≠ 0 :=
    fun h ↦ ha (FaithfulSMul.algebraMap_injective (𝓞 K) K (h.trans (map_zero _).symm))
  dsimp only
  rw [tsum_unit_setIntegral_weightedThetaSummand _ hD hs haK]
  simp only [weightedThetaSummand, rayClass_integral_weighted_thetaSummand_of_span_eq_mul
    η hη a ha A B hspan hs]

/-- A primitive ray character with nontrivial finite conductor has zero residue-character
mean. In the shifted Poisson expansion this removes the constant Fourier coefficient. -/
theorem tsum_rayClass_residueCharacter_eq_zero
    (η : RayClassCharacter 𝔪) (hη : η.IsPrimitive) (hm : 𝔪.finitePart ≠ ⊤) :
    ∑' x : 𝓞 K ⧸ 𝔪.finitePart, (Grossencharacter.ofRayClassCharacter η).residueCharacter x = 0 := by
  classical
  let χ := Grossencharacter.ofRayClassCharacter η
  have hcond : χ.conductor = 𝔪 :=
    (Grossencharacter.conductor_ofRayClassCharacter η).trans
      ((RayClassCharacter.isPrimitive_iff_conductor_eq η).mp hη)
  have hfinite : χ.toHeckeCharacter.finiteConductor = 𝔪.finitePart :=
    χ.finitePart_conductor.symm.trans (congrArg Modulus.finitePart hcond)
  have hχ : χ.residueCharacter ≠ 1 := by
    intro h
    have hdvd := (χ.finiteConductor_dvd_iff_residueCharacter_eq_one ⊤).mpr fun u hu _ ↦ by
      rw [h, MulChar.one_apply hu]
    rw [hfinite, Ideal.dvd_iff_le] at hdvd
    exact hm (top_le_iff.mp hdvd)
  have := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot
  let : Fintype (𝓞 K ⧸ 𝔪.finitePart) := Fintype.ofFinite _
  rw [tsum_fintype]
  exact MulChar.sum_eq_zero_of_ne_one hχ

end ERH
