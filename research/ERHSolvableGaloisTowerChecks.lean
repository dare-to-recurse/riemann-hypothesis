import ERH.SolvableGaloisTower
import Mathlib.FieldTheory.Relrank
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
import TauCeti.FieldTheory.Kummer.Solvable

/-! The solvable tower has two layers for `X³ − 2`, three for `X⁴ − 2`, and zero for
the identity extension. The length check counts prime factors of the degree with multiplicity. -/

open IntermediateField Polynomial TauCeti

private theorem primeTowerLength {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} {t : Fin (n + 1) → IntermediateField F E}
    (ht : StrictAnti t) (hTop : t 0 = ⊤) (hBot : t (Fin.last n) = ⊥)
    (hPrime : ∀ i : Fin n, ((t i.succ).relfinrank (t i.castSucc)).Prime) :
    (Module.finrank F E).primeFactorsList.length = n := by
  let count (j : Fin (n + 1)) := (Module.finrank F (t j)).primeFactorsList.length
  have hcount (j : Fin (n + 1)) : count 0 = count j + j.val := by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hmul := finrank_bot_mul_relfinrank (ht (Fin.castSucc_lt_succ (i := i))).le
      have hpos : 0 < Module.finrank F (t i.succ) := Module.finrank_pos
      have hlen := (Nat.perm_primeFactorsList_mul hpos.ne' (hPrime i).ne_zero).length_eq
      rw [hmul, List.length_append, Nat.primeFactorsList_prime (hPrime i)] at hlen
      change count i.castSucc = count i.succ + 1 at hlen
      rw [ih, hlen, Fin.val_castSucc, Fin.val_succ]
      omega
  have hlast := hcount (Fin.last n)
  dsimp only [count] at hlast
  rw [hTop, hBot, IntermediateField.finrank_top', IntermediateField.finrank_bot,
    Nat.primeFactorsList_one] at hlast
  simpa using hlast

private theorem primeTowerOfLength {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Group.IsSolvable Gal(E/F)] {m : ℕ}
    (hm : (Module.finrank F E).primeFactorsList.length = m) :
    ∃ (t : Fin (m + 1) → IntermediateField F E) (ht : StrictAnti t),
      t 0 = ⊤ ∧ t (Fin.last m) = ⊥ ∧ ∀ i : Fin m,
        let L := extendScalars ((ht (Fin.castSucc_lt_succ (i := i))).le)
        IsGalois (t i.succ) L ∧ IsCyclic Gal(L/t i.succ) ∧
          (Module.finrank (t i.succ) L).Prime ∧
          Nat.card Gal(L/t i.succ) = Module.finrank (t i.succ) L := by
  obtain ⟨n, t, ht, hTop, hBot, hstep⟩ := ERH.exists_prime_cyclic_galois_tower (F := F) (E := E)
  have hn := primeTowerLength ht hTop hBot fun i ↦ by
    rw [relfinrank_eq_finrank_of_le (ht (Fin.castSucc_lt_succ (i := i))).le]
    exact (hstep i).2.2.1
  subst m
  rw [hn]
  exact ⟨t, ht, hTop, hBot, hstep⟩

private abbrev CubicTwoField := (X ^ 3 - C (2 : ℚ)).SplittingField
private abbrev QuarticTwoField := (X ^ 4 - C (2 : ℚ)).SplittingField

private instance : IsGalois ℚ CubicTwoField :=
  IsGalois.of_separable_splitting_field (p := X ^ 3 - C (2 : ℚ)) (by
    simpa [map_ofNat] using irreducible_X_pow_three_sub_two.separable)

private instance : IsGalois ℚ QuarticTwoField :=
  IsGalois.of_separable_splitting_field (p := X ^ 4 - C (2 : ℚ)) (by
    simpa [map_ofNat] using irreducible_X_pow_four_sub_two.separable)

private instance : Group.IsSolvable Gal(CubicTwoField/ℚ) :=
  isSolvable_of_isSplittingField_X_pow_sub_C 3 (2 : ℚ)

private instance : Group.IsSolvable Gal(QuarticTwoField/ℚ) :=
  isSolvable_of_isSplittingField_X_pow_sub_C 4 (2 : ℚ)

example : ∃ t : Fin 3 → IntermediateField ℚ CubicTwoField,
    StrictAnti t ∧ t 0 = ⊤ ∧ t 2 = ⊥ := by
  have h : (Module.finrank ℚ CubicTwoField).primeFactorsList.length = 2 := by
    rw [← IsGalois.card_aut_eq_finrank]
    change (Nat.card (X ^ 3 - C (2 : ℚ)).Gal).primeFactorsList.length = 2
    rw [show X ^ 3 - C (2 : ℚ) = (X ^ 3 - 2 : ℚ[X]) by simp [map_ofNat],
      natCard_gal_X_pow_three_sub_two, show (6 : ℕ) = 2 * 3 by decide]
    calc
      _ = ((2 : ℕ).primeFactorsList ++ (3 : ℕ).primeFactorsList).length :=
        (Nat.perm_primeFactorsList_mul (by decide) (by decide)).length_eq
      _ = _ := by simp [Nat.primeFactorsList_prime Nat.prime_two,
        Nat.primeFactorsList_prime Nat.prime_three]
  obtain ⟨t, ht, hTop, hBot, _⟩ := primeTowerOfLength h
  exact ⟨t, ht, hTop, hBot⟩

example : ∃ t : Fin 4 → IntermediateField ℚ QuarticTwoField,
    StrictAnti t ∧ t 0 = ⊤ ∧ t 3 = ⊥ := by
  have h : (Module.finrank ℚ QuarticTwoField).primeFactorsList.length = 3 := by
    rw [← IsGalois.card_aut_eq_finrank]
    change (Nat.card (X ^ 4 - C (2 : ℚ)).Gal).primeFactorsList.length = 3
    rw [show X ^ 4 - C (2 : ℚ) = (X ^ 4 - 2 : ℚ[X]) by simp [map_ofNat],
      natCard_gal_X_pow_four_sub_two, show (8 : ℕ) = 2 ^ 3 by decide,
      Nat.prime_two.primeFactorsList_pow, List.length_replicate]
  obtain ⟨t, ht, hTop, hBot, _⟩ := primeTowerOfLength h
  exact ⟨t, ht, hTop, hBot⟩

example : ∃ t : Fin 1 → IntermediateField ℚ ℚ, t 0 = ⊤ ∧ t 0 = ⊥ := by
  obtain ⟨t, _, hTop, hBot, _⟩ := primeTowerOfLength (F := ℚ) (E := ℚ) (m := 0) (by
    simp [Module.finrank_self, Nat.primeFactorsList_one])
  exact ⟨t, hTop, hBot⟩
