module

public import ERH.SymmetricThreeFactorization
public import Mathlib.RingTheory.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup

/-! # Conjugation of the primitive cubic Hecke factors -/

public section

open Equiv.Perm Ideal IsDedekindDomain NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField IsMulCommutative

namespace ERH

section Semilinear

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (eR : R ≃+* R) (eS : S ≃+* S)
    (hRS : ∀ x, eS (algebraMap R S x) = algebraMap R S (eR x))

include hRS in
/-- Contraction commutes with compatible ring automorphisms. -/
theorem under_map_of_compatible_equiv (Q : Ideal S) :
    (Q.map eS).under R = (Q.under R).map eR := by
  ext x
  obtain ⟨y, rfl⟩ := eR.surjective x
  rw [Ideal.mem_under, ← hRS, Ideal.apply_mem_of_equiv_iff, Ideal.apply_mem_of_equiv_iff,
    Ideal.mem_under]

include hRS in
/-- Arithmetic Frobenius congruences transport along compatible ring automorphisms. -/
theorem isArithFrobAt_map_of_compatible_equiv {φ φ' : S →ₐ[R] S} {Q : Ideal S}
    (hφ : ∀ x, φ' (eS x) = eS (φ x)) (h : φ.IsArithFrobAt Q) :
    φ'.IsArithFrobAt (Q.map eS) := by
  have hcard : Nat.card (R ⧸ (Q.map eS).under R) = Nat.card (R ⧸ Q.under R) :=
    Nat.card_congr (Ideal.quotientEquiv _ _ eR (under_map_of_compatible_equiv eR eS hRS Q)).symm.toEquiv
  intro z
  obtain ⟨x, rfl⟩ := eS.surjective z
  rw [hcard, hφ, ← map_pow, ← map_sub, Ideal.apply_mem_of_equiv_iff]
  exact h x

end Semilinear

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

omit [IsGalois ℚ E] in
private theorem odd_conj_inv_apply (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (τ : Gal(E/ℚ)) (hτ : e τ ∉ alternatingGroup (Fin 3))
    (g : Gal(E/(s3QuadraticField e))) (x : E) :
    g⁻¹ (τ x) = τ (g x) := by
  have : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have h := (MonoidHom.id (alternatingGroup (Fin 3))).map_conjNormal_alternatingGroup_eq_inv
    hτ (s3QuadraticGaloisEquiv e g)
  have hc := congrArg Subtype.val h
  have he : τ * g.restrictScalars ℚ * τ⁻¹ = (g⁻¹).restrictScalars ℚ := by
    apply e.injective
    -- Compare the alternating permutations through their inclusion into S₃.
    change e τ * (s3QuadraticGaloisEquiv e g : Equiv.Perm (Fin 3)) * (e τ)⁻¹ =
      ((s3QuadraticGaloisEquiv e g)⁻¹ : alternatingGroup (Fin 3)).val at hc
    rw [← map_inv (s3QuadraticGaloisEquiv e), coe_s3QuadraticGaloisEquiv_apply,
      coe_s3QuadraticGaloisEquiv_apply] at hc
    simpa only [map_mul, map_inv] using hc
  have hx := congrArg (fun σ : Gal(E/ℚ) ↦ σ (τ x)) he
  simpa only [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply,
    show τ⁻¹ (τ x) = x from τ.symm_apply_apply x] using hx.symm

open Classical in
private theorem s3_primitiveArtin_weight_map (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (τ : Gal(E/ℚ)) (hτ : e τ ∉ alternatingGroup (Fin 3))
    (ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 (s3QuadraticField e))) :
    let _ := isGalois_s3QuadraticField e
    let eF := RingOfIntegers.mapRingEquiv (τ.restrictNormal (s3QuadraticField e)).toRingEquiv
    (s3ArtinRayCharacter e ψ⁻¹).toMultiplicativeIdealWeight
      ((HeightOneSpectrum.equivOfRingEquiv eF v).asIdeal) =
      (s3ArtinRayCharacter e ψ).toMultiplicativeIdealWeight v.asIdeal := by
  let F := s3QuadraticField e
  have := isAbelianGalois_over_s3QuadraticField e
  have := isGalois_s3QuadraticField e
  let eF := RingOfIntegers.mapRingEquiv (τ.restrictNormal F).toRingEquiv
  let eE := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  intro _ _
  obtain ⟨P, hP, hPO⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 E)
  let Q : HeightOneSpectrum (𝓞 E) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : Q.asIdeal.LiesOver v.asIdeal := hPO
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt F Q.asIdeal Q.ne_bot
  let v' := HeightOneSpectrum.equivOfRingEquiv eF v
  let Q' := HeightOneSpectrum.equivOfRingEquiv eE Q
  have hv' : v'.asIdeal = v.asIdeal.map eF := HeightOneSpectrum.asIdeal_equivOfRingEquiv eF v
  have hQ' : Q'.asIdeal = Q.asIdeal.map eE := HeightOneSpectrum.asIdeal_equivOfRingEquiv eE Q
  have hRS (x : 𝓞 F) : eE (algebraMap (𝓞 F) (𝓞 E) x) =
      algebraMap (𝓞 F) (𝓞 E) (eF x) := by
    apply NumberField.RingOfIntegers.ext
    exact (τ.restrictNormal_commutes F (x : F)).symm
  have : Q'.asIdeal.LiesOver v'.asIdeal := ⟨by
    rw [hv', hQ', under_map_of_compatible_equiv eF eE hRS, Q.asIdeal.over_def v.asIdeal]⟩
  have hτg (g : Gal(E/F)) (x : 𝓞 E) : g⁻¹ • eE x = eE (g • x) := by
    apply NumberField.RingOfIntegers.ext
    exact odd_conj_inv_apply e τ hτ g (x : E)
  have hσ' : IsArithFrobAt (𝓞 F) σ⁻¹ Q'.asIdeal := by
    rw [hQ']
    exact isArithFrobAt_map_of_compatible_equiv eF eE hRS
      (φ := MulSemiringAction.toAlgHom (𝓞 F) (𝓞 E) σ) (hτg σ) hσ
  change (primitiveArtinRayCharacter ψ⁻¹).toMultiplicativeIdealWeight v'.asIdeal =
    (primitiveArtinRayCharacter ψ).toMultiplicativeIdealWeight v.asIdeal
  rw [primitiveRayCharacter_artin_weight ψ⁻¹ v' Q' hσ',
      primitiveRayCharacter_artin_weight ψ v Q hσ]
  have hIg (g : Gal(E/F)) : g⁻¹ ∈ Q'.asIdeal.inertia Gal(E/F) ↔
      g ∈ Q.asIdeal.inertia Gal(E/F) := by
    rw [Ideal.mem_inertia, Ideal.mem_inertia, hQ']
    constructor
    · intro h x
      specialize h (eE x)
      rwa [hτg, ← map_sub, Ideal.apply_mem_of_equiv_iff] at h
    · intro h y
      obtain ⟨x, rfl⟩ := eE.surjective y
      rw [hτg, ← map_sub, Ideal.apply_mem_of_equiv_iff]
      exact h x
  have hI : Q'.asIdeal.inertia Gal(E/F) ≤ (ψ⁻¹).ker ↔ Q.asIdeal.inertia Gal(E/F) ≤ ψ.ker := by
    constructor
    · intro h g hg
      simpa [MonoidHom.mem_ker] using h ((hIg g).2 hg)
    · intro h g hg
      simpa [MonoidHom.mem_ker] using h ((hIg g⁻¹).1 (by simpa using hg))
  rw [hI]
  change _ = if Q.asIdeal.inertia Gal(E/F) ≤ ψ.ker then (ψ σ : ℂ) else 0
  simp

/-- Odd conjugation of ideals identifies the primitive inverse character's Hecke L-function
with the original one, including at primes with nontrivial inertia. -/
theorem heckeLFunctionC_s3_inv (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ) :
    heckeLFunctionC (s3ArtinRayCharacter e ψ⁻¹) =
      heckeLFunctionC (s3ArtinRayCharacter e ψ) := by
  let F := s3QuadraticField e
  have := isGalois_s3QuadraticField e
  let τ := e.symm (Equiv.swap 0 1)
  have hτ : e τ ∉ alternatingGroup (Fin 3) := by
    rw [show e τ = Equiv.swap 0 1 from e.apply_symm_apply _, mem_alternatingGroup,
      sign_swap (by decide)]
    decide
  let eF := RingOfIntegers.mapRingEquiv (τ.restrictNormal F).toRingEquiv
  let f := HeightOneSpectrum.equivOfRingEquiv eF
  rw [heckeLFunctionC_def, heckeLFunctionC_def]
  apply TauCeti.meromorphicContinuation_congr
  intro s hs
  have hinv := f.hasProd_iff.mpr (rayClassCharacter_hasProd_eulerFactor (s3ArtinRayCharacter e ψ⁻¹) s hs)
  have heq : (fun v : HeightOneSpectrum (𝓞 F) ↦
        (1 - (s3ArtinRayCharacter e ψ⁻¹).toMultiplicativeIdealWeight (f v).asIdeal *
          ((f v).asIdeal.absNorm : ℂ) ^ (-s))⁻¹) =
      fun v ↦ (1 - (s3ArtinRayCharacter e ψ).toMultiplicativeIdealWeight v.asIdeal *
        (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
    funext v
    have hw := s3_primitiveArtin_weight_map e τ hτ ψ v
    change (s3ArtinRayCharacter e ψ⁻¹).toMultiplicativeIdealWeight (f v).asIdeal = _ at hw
    have hN : (f v).asIdeal.absNorm = v.asIdeal.absNorm := by
      change (HeightOneSpectrum.equivOfRingEquiv eF v).asIdeal.absNorm = _
      rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, Ideal.absNorm_map_of_ringEquiv]
    rw [hw, hN]
  simp only [Function.comp_def, heq] at hinv
  exact hinv.unique (rayClassCharacter_hasProd_eulerFactor (s3ArtinRayCharacter e ψ) s hs)

/-- The zeta function of the sextic field contains the same cubic Hecke factor twice. -/
theorem dedekindZetaC_s3_eq_mul_cubicFactor_sq (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (hF : HasPrimitiveHeckeContinuation (s3QuadraticField e))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    dedekindZetaC E s = dedekindZetaC (s3QuadraticField e) s *
      heckeLFunctionC (s3ArtinRayCharacter e ψ) s ^ 2 := by
  rw [dedekindZetaC_s3_eq_mul_cubicFactors e hF hψ h₀ h₁, heckeLFunctionC_s3_inv,
    pow_two, mul_assoc]

end ERH
