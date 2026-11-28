module

public import ERH.AbelianFactorization
public import ERH.SymmetricThreeCharacters
public import ERH.SymmetricThreeFields

/-! # The primitive cubic character factor in an S₃ zeta function -/

public noncomputable section

open Equiv.Perm NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped IsMulCommutative

namespace ERH

variable {E : Type} [Field E] [NumberField E]

/-- The cyclic cubic layer has nontrivial characters. -/
theorem exists_s3_nontrivial_character (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3)) :
    ∃ ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ, ψ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := exists_a3_nontrivial_character
  let a := s3QuadraticGaloisEquiv e
  refine ⟨χ.comp a.toMonoidHom, fun h ↦ hχ ?_⟩
  apply DFunLike.ext
  intro g
  obtain ⟨γ, rfl⟩ := a.surjective g
  simpa using DFunLike.congr_fun h γ

private theorem s3_character_transport_ne_one (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) :
    ψ.comp (s3QuadraticGaloisEquiv e).symm.toMonoidHom ≠ 1 := by
  intro h
  apply hψ
  apply DFunLike.ext
  intro g
  simpa using DFunLike.congr_fun h (s3QuadraticGaloisEquiv e g)

/-- A fixed nontrivial character and its inverse exhaust the nontrivial cubic characters. -/
theorem s3_character_cases (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1)
    (θ : Gal(E/(s3QuadraticField e)) →* ℂˣ) :
    θ = 1 ∨ θ = ψ ∨ θ = ψ⁻¹ := by
  let a := s3QuadraticGaloisEquiv e
  have htransport := s3_character_transport_ne_one e hψ
  rcases monoidHom_alternatingGroup_eq_one_or_eq_or_eq_inv htransport
      (θ.comp a.symm.toMonoidHom) with h | h | h
  · exact Or.inl (DFunLike.ext _ _ fun g ↦ by simpa [a] using DFunLike.congr_fun h (a g))
  · exact Or.inr (Or.inl (DFunLike.ext _ _ fun g ↦ by simpa [a] using DFunLike.congr_fun h (a g)))
  · exact Or.inr (Or.inr (DFunLike.ext _ _ fun g ↦ by simpa [a] using DFunLike.congr_fun h (a g)))

/-- The inverse of a nontrivial cubic character is distinct from that character. -/
theorem s3_character_inv_ne (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) : ψ⁻¹ ≠ ψ := by
  let a := s3QuadraticGaloisEquiv e
  let χ := ψ.comp a.symm.toMonoidHom
  have hχ : χ ≠ 1 := s3_character_transport_ne_one e hψ
  have hodd : Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
    rw [mem_alternatingGroup, sign_swap (by decide)]
    decide
  intro h
  apply (a3_odd_conjugation_swap χ hχ hodd).2
  apply DFunLike.ext
  intro g
  simpa [χ] using DFunLike.congr_fun h (a.symm g)

/-- Every nontrivial character of the cyclic cubic layer has order three. -/
theorem orderOf_s3_character (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) : orderOf ψ = 3 := by
  have hcard : Nat.card Gal(E/(s3QuadraticField e)) = 3 :=
    (Nat.card_congr (s3QuadraticGaloisEquiv e).toEquiv).trans card_alternatingGroup_fin_three
  have hψ3 : ψ ^ 3 = 1 := by
    ext g : 1
    rw [MonoidHom.pow_apply, ← map_pow, ← hcard, pow_card_eq_one', map_one,
      MonoidHom.one_apply]
  exact (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hψ3) |>.resolve_left
    (fun h ↦ hψ (orderOf_eq_one_iff.mp h))

variable [IsGalois ℚ E]

/-- The primitive ray presentation of a character from the cyclic cubic layer. -/
abbrev s3ArtinRayCharacter (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    (ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ) :=
  let _ := isAbelianGalois_over_s3QuadraticField e
  primitiveArtinRayCharacter ψ

/-- The primitive ray character inducing the nontrivial cubic factor has order three. -/
theorem orderOf_s3ArtinRayCharacter (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) :
    orderOf (s3ArtinRayCharacter e ψ) = 3 := by
  have := isAbelianGalois_over_s3QuadraticField e
  exact (orderOf_primitiveArtinRayCharacter ψ).trans (orderOf_s3_character e hψ)

/-- The sextic zeta function is the product of the quadratic zeta and the two nontrivial
primitive Hecke factors at points of holomorphy. -/
theorem dedekindZetaC_s3_eq_mul_cubicFactors_of_analyticAt
    (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {s : ℂ} (hs : s ≠ 1)
    (hhol : ∀ θ : Gal(E/(s3QuadraticField e)) →* ℂˣ,
      AnalyticAt ℂ (heckeLFunctionC (s3ArtinRayCharacter e θ)) s)
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1) :
    dedekindZetaC E s = dedekindZetaC (s3QuadraticField e) s *
      heckeLFunctionC (s3ArtinRayCharacter e ψ) s *
      heckeLFunctionC (s3ArtinRayCharacter e ψ⁻¹) s := by
  classical
  let F := s3QuadraticField e
  have := isAbelianGalois_over_s3QuadraticField e
  rw [dedekindZetaC_eq_prod_primitiveArtin_of_analyticAt (K := F) hs hhol]
  have hu : (Finset.univ : Finset (Gal(E/F) →* ℂˣ)) = {1, ψ, ψ⁻¹} := by
    ext θ
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact s3_character_cases e hψ θ
  rw [hu]
  have hne : ψ⁻¹ ≠ 1 := by
    intro h
    apply hψ
    apply DFunLike.ext
    intro γ
    simpa only [MonoidHom.inv_apply, MonoidHom.one_apply, inv_eq_one] using DFunLike.congr_fun h γ
  have hinv : ψ⁻¹ ≠ ψ := s3_character_inv_ne e hψ
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Ne.symm hψ, Ne.symm hne,
    Ne.symm hinv, not_false_eq_true, or_self, Finset.prod_singleton, heckeLFunctionC_primitiveArtin_one]
  exact (mul_assoc _ _ _).symm

/-- In the critical strip the sextic zeta function factors into the quadratic zeta and the two
primitive cubic Hecke L-functions. -/
theorem dedekindZetaC_s3_eq_mul_cubicFactors (e : Gal(E/ℚ) ≃* Equiv.Perm (Fin 3))
    {ψ : Gal(E/(s3QuadraticField e)) →* ℂˣ} (hψ : ψ ≠ 1)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    dedekindZetaC E s = dedekindZetaC (s3QuadraticField e) s *
      heckeLFunctionC (s3ArtinRayCharacter e ψ) s *
      heckeLFunctionC (s3ArtinRayCharacter e ψ⁻¹) s := by
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  exact dedekindZetaC_s3_eq_mul_cubicFactors_of_analyticAt e hs
    (fun θ ↦ analyticAt_heckeLFunctionC (s3ArtinRayCharacter e θ) h₀ hs) hψ

end ERH
