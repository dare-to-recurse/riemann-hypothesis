module

public import ERH.AbelianFactorization
public import ERH.HeckeEquivalence
public import ERH.Specification
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.NumberTheory.RamificationInertia.Galois

/-! # Exact ERH propagation through a prime-degree Galois layer -/

public section

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open IsDedekindDomain NumberField
open scoped NumberField

namespace ERH

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The Galois group of a Galois extension of prime degree is cyclic and hence abelian. -/
theorem isAbelianGalois_of_prime_finrank [IsGalois K L] (hp : (Module.finrank K L).Prime) :
    IsAbelianGalois K L := by
  let hprime : Fact (Nat.card Gal(L/K)).Prime := ⟨IsGalois.card_aut_eq_finrank K L ▸ hp⟩
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card rfl
  exact IsAbelianGalois.of_isCyclic K L

/-- ERH for an abelian extension is equivalent to ERH for the base and Hecke RH for
every nontrivial primitive factor of the relative zeta product. -/
theorem extendedRiemannHypothesis_abelian_iff [IsAbelianGalois K L] :
    ExtendedRiemannHypothesis L ↔ ExtendedRiemannHypothesis K ∧
      ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → HeckeGRH (primitiveArtinRayCharacter ψ) := by
  rw [extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine,
    extendedRiemannHypothesis_iff_dedekindZetaZerosOnLine]
  constructor
  · intro h
    constructor
    · intro s h₀ h₁ hzero
      exact h s h₀ h₁ ((dedekindZetaC_eq_zero_iff_base_or_nontrivialArtin_zero (K := K) h₀ h₁).mpr
        (Or.inl hzero))
    · intro ψ hψ
      apply (heckeGRH_iff_strip_zeros _).mpr
      intro s h₀ h₁ hzero
      exact h s h₀ h₁ ((dedekindZetaC_eq_zero_iff_base_or_nontrivialArtin_zero (K := K) h₀ h₁).mpr
        (Or.inr ⟨ψ, hψ, hzero⟩))
  · rintro ⟨hK, hFactors⟩ s h₀ h₁ hzero
    rcases (dedekindZetaC_eq_zero_iff_base_or_nontrivialArtin_zero (K := K) h₀ h₁).mp hzero with
      hBase | ⟨ψ, hψ, hFactor⟩
    · exact hK s h₀ h₁ hBase
    · exact (heckeGRH_iff_strip_zeros _).mp (hFactors ψ hψ) s h₀ h₁ hFactor

/-- A cyclic prime-degree layer propagates ERH in both directions, with exactly the
nontrivial relative Hecke hypotheses required for ascent. -/
theorem extendedRiemannHypothesis_prime_layer_iff [IsGalois K L]
    (hp : (Module.finrank K L).Prime) :
    let _ : IsAbelianGalois K L := isAbelianGalois_of_prime_finrank hp
    ExtendedRiemannHypothesis L ↔ ExtendedRiemannHypothesis K ∧
      ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → HeckeGRH (primitiveArtinRayCharacter ψ) := by
  let hAbelian : IsAbelianGalois K L := isAbelianGalois_of_prime_finrank hp
  exact extendedRiemannHypothesis_abelian_iff

/-- At a ramified prime of a prime-degree Galois layer, inertia is the full relative
Galois group. Every nontrivial primitive factor therefore has Euler factor one there. -/
theorem primitiveArtinWeight_eq_zero_of_ramified_prime_degree [IsAbelianGalois K L]
    (hp : (Module.finrank K L).Prime) {ψ : Gal(L/K) →* ℂˣ} (hψ : ψ ≠ 1)
    (v : HeightOneSpectrum (𝓞 K)) (Q : HeightOneSpectrum (𝓞 L)) [Q.asIdeal.LiesOver v.asIdeal]
    (hQ : Q.asIdeal.ramificationIdx (𝓞 K) ≠ 1) :
    (primitiveArtinRayCharacter ψ).toMultiplicativeIdealWeight v.asIdeal = 0 := by
  classical
  let hprime : Fact (Nat.card Gal(L/K)).Prime := ⟨IsGalois.card_aut_eq_finrank K L ▸ hp⟩
  have : Finite (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (HeightOneSpectrum.under (𝓞 K) Q).ne_bot
  have hI : Q.asIdeal.inertia Gal(L/K) ≠ ⊥ := by
    intro he
    apply hQ
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) (G := Gal(L/K)) Q.asIdeal, he]
    simp
  have htop : Q.asIdeal.inertia Gal(L/K) = ⊤ :=
    (Q.asIdeal.inertia Gal(L/K)).eq_bot_or_eq_top_of_prime_card.resolve_left hI
  have hker : ¬ Q.asIdeal.inertia Gal(L/K) ≤ ψ.ker := by
    simpa only [htop, top_le_iff, MonoidHom.ker_eq_top_iff] using hψ
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q.asIdeal Q.ne_bot
  exact (primitiveRayCharacter_artin_weight ψ v Q hσ).trans (ite_eq_right hker)

end ERH
