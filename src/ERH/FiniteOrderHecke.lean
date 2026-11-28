module

public import ERH.Specification
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.LFunctions.Hecke.ModulusOne
import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Conductor

/-! # Finite-order Hecke characters at their minimal conductor -/

public section

open Complex IsDedekindDomain NumberField Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField

namespace ERH

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-- The primitive representative of a finite-order idèle class character is taken at its
minimal conductor, including the real places in its modulus. -/
noncomputable def primitiveRayCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    RayClassCharacter (χ.conductor hχ) :=
  χ.rayClassCharacterAt (χ.conductor hχ) (χ.mem_range_ofRayClassCharacter_conductor hχ)

@[simp]
theorem ofRayClassCharacter_primitiveRayCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    HeckeCharacter.ofRayClassCharacter (χ.conductor hχ) (primitiveRayCharacter χ hχ) = χ :=
  χ.ofRayClassCharacter_rayClassCharacterAt _ _

theorem primitiveRayCharacter_isPrimitive (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) :
    (primitiveRayCharacter χ hχ).IsPrimitive :=
  HeckeCharacter.isPrimitive_rayClassCharacterAt_conductor hχ

/-- Finite Euler factors at primes outside the conductor use the idèle character's value on
a local uniformizer. -/
theorem primitiveRayCharacter_weight_of_notMem_support (χ : HeckeCharacter K)
    (hχ : χ.IsFiniteOrder) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ (χ.conductor hχ).support)
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) :
    (primitiveRayCharacter χ hχ).toMultiplicativeIdealWeight v.asIdeal = χ.finiteComponent v π := by
  let η := primitiveRayCharacter χ hχ
  have h := HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer η hv hπ
  rw [ofRayClassCharacter_primitiveRayCharacter] at h
  rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo η
    (Ideal.isPrimeTo_asIdeal_iff.mpr hv)]
  exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) h.symm

/-- The local weight vanishes at exactly the finite primes of the primitive conductor, so the
Euler factor at those primes is one. -/
theorem primitiveRayCharacter_weight_eq_zero_iff (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (v : HeightOneSpectrum (𝓞 K)) :
    (primitiveRayCharacter χ hχ).toMultiplicativeIdealWeight v.asIdeal = 0 ↔
      χ.conductorExponent v ≠ 0 := by
  rw [← MultiplicativeIdealWeight.mem_badPrimes, RayClassCharacter.badPrimes_toMultiplicativeIdealWeight,
    Finset.mem_coe, Modulus.mem_support_iff_exponent_ne_zero, HeckeCharacter.exponent_conductor hχ]

/-- The infinite part of the primitive ray modulus consists of precisely the real places
where the idèle character has sign parity one. -/
theorem primitiveRayCharacter_realPlace_iff (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (w : {w : InfinitePlace K // w.IsReal}) :
    w ∈ (χ.conductor hχ).infinitePart ↔ χ.infinityType.realParity w = 1 :=
  HeckeCharacter.mem_conductor_infinitePart_iff hχ w

/-- Each Euler denominator deleted on inflation is nonzero in the open right half-plane. -/
theorem deletedHeckeEulerFactor_ne_zero (η : RayClassCharacter 𝔪)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) {s : ℂ} (hs : 0 < s.re) :
    1 - η.toMultiplicativeIdealWeight v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  have hnorm : ‖η.toMultiplicativeIdealWeight v.asIdeal‖ = 1 := by
    have hgood : η.toUnitaryIdealWeight.val.IsGood v.asIdeal := by
      rw [RayClassCharacter.val_toUnitaryIdealWeight]
      apply (MultiplicativeIdealWeight.apply_ne_zero_iff_isGood _ _).mp
      rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo η
        (Ideal.isPrimeTo_asIdeal_iff.mpr hv)]
      exact Units.ne_zero _
    simpa using η.toUnitaryIdealWeight.norm_eq_one hgood
  intro hz
  exact hs.ne' (re_eq_zero_of_one_sub_mul_ofReal_cpow_neg_eq_zero
    (one_lt_two.trans_le (TauCeti.two_le_absNorm_asIdeal_real v)) hnorm (by simpa using hz))

/-- Inflating a ray class character preserves its zero divisor in the open critical strip.
The change-of-modulus order identity uses the nonvanishing finite Euler correction. -/
theorem heckeGRH_induced_iff (η : RayClassCharacter 𝔪) (h : 𝔪 ∣ 𝔫) :
    TauCeti.HeckeGRH (η.induced h) ↔ TauCeti.HeckeGRH η := by
  rw [TauCeti.heckeGRH_def, TauCeti.heckeGRH_def]
  refine forall₂_congr fun s hs ↦ ?_
  rw [MeromorphicOn.divisor_apply (meromorphicNFOn_heckeLFunctionC _).meromorphicOn (mem_univ s),
    MeromorphicOn.divisor_apply (meromorphicNFOn_heckeLFunctionC _).meromorphicOn (mem_univ s),
    η.meromorphicOrderAt_heckeLFunctionC_induced h ((mem_reProdIm.mp hs).1.1).ne']

/-- The canonical continued function agrees with the defining series on its half-plane of
absolute convergence. This condition excludes the zero fallback for a nonzero series. -/
def HasHeckeContinuation (η : RayClassCharacter 𝔪) : Prop :=
  EqOn (heckeLFunctionC η) (LSeries (normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction))
    {s | 1 < s.re}

/-- Read the continued L-function as its Dirichlet series in the half-plane of absolute
convergence when continuation has been established. -/
theorem heckeLFunctionC_eq_LSeries_of_hasHeckeContinuation (η : RayClassCharacter 𝔪)
    (h : HasHeckeContinuation η) {s : ℂ} (hs : 1 < s.re) :
    heckeLFunctionC η s =
      LSeries (normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction) s :=
  h hs

/-- The canonical continuation agrees with the series exactly when a whole-plane meromorphic
normal form extending the series exists. -/
theorem hasHeckeContinuation_iff_exists (η : RayClassCharacter 𝔪) :
    HasHeckeContinuation η ↔ ∃ F : ℂ → ℂ, MeromorphicNFOn F univ ∧
      EqOn F (LSeries (normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction))
        {s | 1 < s.re} := by
  constructor
  · exact fun h ↦ ⟨_, meromorphicNFOn_heckeLFunctionC η, h⟩
  · intro h
    unfold HasHeckeContinuation
    rw [heckeLFunctionC_def]
    exact meromorphicContinuation_eqOn h

/-- Inflating a ray class character preserves existence of its meromorphic continuation. -/
theorem hasHeckeContinuation_induced_iff (η : RayClassCharacter 𝔪) (h : 𝔪 ∣ 𝔫) :
    HasHeckeContinuation (η.induced h) ↔ HasHeckeContinuation η := by
  constructor
  · intro hC s hs
    have hEq := hC hs
    rw [heckeLFunctionC_induced h η hs, η.LSeries_induced h hs] at hEq
    exact mul_right_cancel₀ (η.eulerCorrection_ne_zero 𝔫 (zero_lt_one.trans hs).ne') hEq
  · intro hC s hs
    rw [heckeLFunctionC_induced h η hs, η.LSeries_induced h hs, hC hs]

/-- Ideal class characters, including the trivial one, have meromorphic continuation. -/
theorem hasHeckeContinuation_modulus_one (η : RayClassCharacter (Modulus.one K)) :
    HasHeckeContinuation η :=
  fun _ hs ↦ heckeLFunctionC_eq_LSeries_of_modulus_one η hs

/-- Every ray class L-series over the rational field has meromorphic continuation,
by the dictionary with primitive Dirichlet characters. -/
theorem hasHeckeContinuation_rat {𝔪 : Modulus ℚ} (η : RayClassCharacter 𝔪) :
    HasHeckeContinuation η := by
  rw [← PrimitiveRayClassCharacter.induced_character_of η, hasHeckeContinuation_induced_iff]
  let ψ := PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter.symm
    (PrimitiveRayClassCharacter.of η)
  have hψ := PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter.apply_symm_apply
    (PrimitiveRayClassCharacter.of η)
  rw [← hψ]
  intro s hs
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  rw [PrimitiveDirichletCharacter.heckeLFunctionC_toPrimitiveRayClassCharacter_apply ψ (.inl h₁),
    ψ.character.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun {_} hn ↦
    (PrimitiveDirichletCharacter.normCoeff_toPrimitiveRayClassCharacter ψ hn).symm) s

/-- Every continued ray class L-function over ℚ is holomorphic away from the possible
principal pole at one. -/
theorem analyticAt_heckeLFunctionC_rat {𝔪 : Modulus ℚ} (η : RayClassCharacter 𝔪)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (heckeLFunctionC η) s := by
  let b := PrimitiveRayClassCharacter.of η
  let ψ := PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter.symm b
  have hψ : PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter ψ = b :=
    PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter.apply_symm_apply b
  have hprim : AnalyticAt ℂ (heckeLFunctionC b.character) s := by
    apply ((meromorphicNFOn_heckeLFunctionC b.character)
      (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [← hψ, meromorphicOrderAt_congr
      (PrimitiveDirichletCharacter.heckeLFunctionC_toPrimitiveRayClassCharacter_eventuallyEq ψ s)]
    exact (ψ.character.analyticAt_LFunction (.inl hs)).meromorphicOrderAt_nonneg
  apply ((meromorphicNFOn_heckeLFunctionC η)
    (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_congr (heckeLFunctionC_eventuallyEq_primitive η s)]
  exact (hprim.fun_mul
    ((b.character.differentiable_eulerCorrection 𝔪).analyticAt s)).meromorphicOrderAt_nonneg

/-- The analytic input for the finite-order equivalence consists of meromorphic continuation
of each primitive series and holomorphy of its continued function in the open strip. -/
def HasPrimitiveHeckeContinuation (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ {𝔪 : Modulus K} (η : RayClassCharacter 𝔪), η.IsPrimitive →
    HasHeckeContinuation η ∧ AnalyticOnNhd ℂ (heckeLFunctionC η) {s | 0 < s.re ∧ s.re < 1}

theorem HasPrimitiveHeckeContinuation.hasHeckeContinuation
    (h : HasPrimitiveHeckeContinuation K) {η : RayClassCharacter 𝔪} (hη : η.IsPrimitive) :
    HasHeckeContinuation η :=
  (h η hη).1

theorem HasPrimitiveHeckeContinuation.analyticAt
    (h : HasPrimitiveHeckeContinuation K) {η : RayClassCharacter 𝔪} (hη : η.IsPrimitive)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) : AnalyticAt ℂ (heckeLFunctionC η) s :=
  (h η hη).2 s ⟨h₀, h₁⟩

/-- The rational field satisfies both analytic hypotheses for arbitrary primitive conductors. -/
theorem hasPrimitiveHeckeContinuation_rat : HasPrimitiveHeckeContinuation ℚ := by
  intro 𝔪 η _
  refine ⟨hasHeckeContinuation_rat η, fun s hs ↦ ?_⟩
  have h₁ := hs.2
  exact analyticAt_heckeLFunctionC_rat η (by rintro rfl; simp at h₁)

/-- The strip predicate of a finite-order idèle class character asserts genuine continuation
and the critical-line property at its minimal conductor. -/
def FiniteOrderHeckeGRH (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder) : Prop :=
  HasHeckeContinuation (primitiveRayCharacter χ hχ) ∧
    TauCeti.HeckeGRH (primitiveRayCharacter χ hχ)

/-- A presentation at any modulus gives the same continuation and strip predicates as the
primitive idèle class character. This includes imprimitive presentations. -/
theorem finiteOrderHeckeGRH_iff_rayClassCharacter (χ : HeckeCharacter K) (hχ : χ.IsFiniteOrder)
    (η : RayClassCharacter 𝔪) (hη : HeckeCharacter.ofRayClassCharacter 𝔪 η = χ) :
    FiniteOrderHeckeGRH χ hχ ↔ HasHeckeContinuation η ∧ TauCeti.HeckeGRH η := by
  have h : χ.conductor hχ ∣ 𝔪 :=
    (HeckeCharacter.conductor_dvd_iff hχ).mpr ⟨η, hη⟩
  have hind : (primitiveRayCharacter χ hχ).induced h = η := by
    apply HeckeCharacter.ofRayClassCharacter_injective
    rw [HeckeCharacter.ofRayClassCharacter_induced, ofRayClassCharacter_primitiveRayCharacter, hη]
  rw [← hind]
  exact (hasHeckeContinuation_induced_iff _ h).symm.and (heckeGRH_induced_iff _ h).symm

/-- The trivial idèle class character has precisely the Dedekind zeta strip predicate. -/
theorem finiteOrderHeckeGRH_one_iff (K : Type*) [Field K] [NumberField K]
    (h : (1 : HeckeCharacter K).IsFiniteOrder) :
    FiniteOrderHeckeGRH 1 h ↔ DedekindZetaZerosOnLine K :=
  (finiteOrderHeckeGRH_iff_rayClassCharacter 1 h
    (1 : RayClassCharacter (Modulus.one K)) (map_one _)).trans
    ((and_iff_right (hasHeckeContinuation_modulus_one _)).trans
      ((TauCeti.heckeGRH_one_iff_dedekindERH K).trans (dedekindERH_iff_dedekindZetaZerosOnLine K)))

end ERH
