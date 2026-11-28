module

public import ERH.RayThetaDecay
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta
public import TauCeti.NumberTheory.NumberField.Global.Counting.CongruenceLattice

/-! # Poisson summation for a primitive ray theta series -/

public noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField nonZeroDivisors Real Pointwise Topology

namespace ERH

/-- Restriction to an ideal coprime to the modulus surjects onto the residue ring. -/
theorem ideal_quotient_mk_surjective_of_isCoprime {R : Type*} [CommRing R]
    {A M : Ideal R} (hAM : IsCoprime A M) :
    Function.Surjective (fun a : A ↦ Ideal.Quotient.mk M (a : R)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hAM.exists
  have ha1 : Ideal.Quotient.mk M a = 1 := by
    have he := congrArg (Ideal.Quotient.mk M) hab
    rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_one] at he
  intro v
  obtain ⟨r, rfl⟩ := (Ideal.Quotient.mk_surjective (I := M)) v
  refine ⟨⟨r * a, A.mul_mem_left r ha⟩, ?_⟩
  simp [ha1]

variable {K : Type*} [Field K] [NumberField K]

/-- The integral elements of an integral ideal are the points of its fractional-ideal subtype. -/
private def integralIdealPointEquiv (A : (Ideal (𝓞 K))⁰) :
    A.val ≃ (FractionalIdeal.mk0 K A : Submodule (𝓞 K) K) :=
  Equiv.ofBijective (fun a ↦ ⟨(a.val : K), by
    rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.mem_coeIdeal_of_mem _ a.property⟩) ⟨
    fun a b h ↦ Subtype.ext (RingOfIntegers.ext (congrArg
      (fun z : (FractionalIdeal.mk0 K A : Submodule (𝓞 K) K) ↦ (z : K)) h)),
    fun x ↦ by
      let t : K := x.val
      have hx : t ∈ (FractionalIdeal.mk0 K A : Submodule (𝓞 K) K) := x.property
      rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coe_mk0] at hx
      obtain ⟨a, ha, hax⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
      exact ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩

private theorem integralIdealPointEquiv_spec (A : (Ideal (𝓞 K))⁰) (a : A.val) :
    (integralIdealPointEquiv A a).val = (a.val : K) := rfl

/-- Choosing a lift in `A` of each residue identifies `A` with the product of its residue
ring and the congruence ideal `A * M`. -/
def idealResidueProductEquiv {R : Type*} [CommRing R]
    {A M : Ideal R} (hAM : IsCoprime A M) (r : R ⧸ M → A)
    (hr : ∀ c, Ideal.Quotient.mk M (r c : R) = c) :
    (R ⧸ M) × (A * M : Ideal R) ≃ A where
  toFun p := ⟨(r p.1 : R) + (p.2 : R), A.add_mem (r p.1).property
    (Ideal.mul_le_left p.2.property)⟩
  invFun a :=
    ⟨Ideal.Quotient.mk M (a : R), ⟨(a : R) - (r (Ideal.Quotient.mk M (a : R)) : R), by
      rw [Ideal.mul_eq_inf_of_isCoprime hAM]
      exact ⟨A.sub_mem a.property (r _).property,
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hr _).symm⟩⟩⟩
  left_inv := by
    rintro ⟨c, b⟩
    have hb : Ideal.Quotient.mk M (b : R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right b.property)
    apply Prod.ext
    · simp [hr, hb]
    · apply Subtype.ext
      change (r c : R) + (b : R) - (r (Ideal.Quotient.mk M ((r c : R) + (b : R))) : R) = (b : R)
      simp [hr, hb]
  right_inv a := Subtype.ext (add_sub_cancel _ _)

variable {𝔪 : Modulus K}

private def congIdealLatticeEquiv (𝔪 : Modulus K) (A : (Ideal (𝓞 K))⁰) :
    ((A : Ideal (𝓞 K)) * 𝔪.finitePart : Ideal (𝓞 K)) ≃
      congruenceLattice 𝔪 (FractionalIdeal.mk0 K A) :=
  Equiv.ofBijective (fun a ↦ ⟨mixedEmbedding K (a.val : K), by
    rw [← SetLike.mem_coe, coe_congruenceLattice_mk0_eq_image]
    exact ⟨a.val, a.property, rfl⟩⟩) ⟨
    fun a b h ↦ Subtype.ext <| RingOfIntegers.ext <|
      mixedEmbedding_injective K (congrArg Subtype.val h),
    fun x ↦ by
      have hx := x.property
      rw [← SetLike.mem_coe, coe_congruenceLattice_mk0_eq_image] at hx
      obtain ⟨a, ha, hax⟩ := hx
      exact ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩

/-- The integral points of an ideal are the disjoint union of translates of the congruence
lattice, indexed by the residue ring. -/
def idealResidueLatticeEquiv (𝔪 : Modulus K) (A : (Ideal (𝓞 K))⁰)
    (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart) (r : 𝓞 K ⧸ 𝔪.finitePart → A.val)
    (hr : ∀ c, Ideal.Quotient.mk 𝔪.finitePart (r c : 𝓞 K) = c) :
    (𝓞 K ⧸ 𝔪.finitePart) × congruenceLattice 𝔪 (FractionalIdeal.mk0 K A) ≃ A.val :=
  ((Equiv.refl _).prodCongr (congIdealLatticeEquiv 𝔪 A).symm).trans (idealResidueProductEquiv hAM r hr)

theorem idealResidueLatticeEquiv_spec (𝔪 : Modulus K) (A : (Ideal (𝓞 K))⁰)
    (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart) (r : 𝓞 K ⧸ 𝔪.finitePart → A.val)
    (hr : ∀ c, Ideal.Quotient.mk 𝔪.finitePart (r c : 𝓞 K) = c)
    (p : (𝓞 K ⧸ 𝔪.finitePart) × congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)) :
    let a := idealResidueLatticeEquiv 𝔪 A hAM r hr p
    Ideal.Quotient.mk 𝔪.finitePart (a : 𝓞 K) = p.1 ∧
      mixedEmbedding K (a.val : K) = mixedEmbedding K ((r p.1).val : K) + (p.2 : mixedSpace K) := by
  let b := (congIdealLatticeEquiv 𝔪 A).symm p.2
  have hb : Ideal.Quotient.mk 𝔪.finitePart (b.val : 𝓞 K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right b.property)
  have hbx : mixedEmbedding K (b.val : K) = (p.2 : mixedSpace K) :=
    congrArg Subtype.val ((congIdealLatticeEquiv 𝔪 A).apply_symm_apply p.2)
  change Ideal.Quotient.mk 𝔪.finitePart ((r p.1 : 𝓞 K) + b.val) = p.1 ∧
    mixedEmbedding K ((((r p.1 : 𝓞 K) + b.val) : 𝓞 K) : K) = _
  constructor
  · simp [hr, hb]
  · change (mixedEmbedding K) (algebraMap (𝓞 K) K (_ + _)) = _
    rw [map_add, map_add, hbx]

/-- Reindex a convergent weighted lattice sum by the finitely many residue cosets of the
congruence lattice. -/
theorem tsum_ideal_eq_sum_residue_tsum_congruenceLattice
    (𝔪 : Modulus K) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (A : (Ideal (𝓞 K))⁰)
    (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart) (r : 𝓞 K ⧸ 𝔪.finitePart → A.val)
    (hr : ∀ c, Ideal.Quotient.mk 𝔪.finitePart (r c : 𝓞 K) = c)
    (c : (𝓞 K ⧸ 𝔪.finitePart) → ℂ) (f : mixedSpace K → ℂ)
    (hf : Summable fun a : A.val ↦ c (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
      f (mixedEmbedding K (a.val : K))) :
    (∑' a : A.val, c (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
        f (mixedEmbedding K (a.val : K))) =
      ∑ q : 𝓞 K ⧸ 𝔪.finitePart, c q *
        ∑' l : congruenceLattice 𝔪 (FractionalIdeal.mk0 K A),
          f (mixedEmbedding K ((r q).val : K) + (l : mixedSpace K)) := by
  let F : A.val → ℂ := fun a ↦ c (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
    f (mixedEmbedding K (a.val : K))
  let e := idealResidueLatticeEquiv 𝔪 A hAM r hr
  have hprod : Summable (F ∘ e) := e.summable_iff.mpr hf
  change (∑' a, F a) = _
  rw [← e.tsum_eq F]
  change (∑' p, (F ∘ e) p) = _
  rw [hprod.tsum_prod' fun q ↦ hprod.comp_injective (Prod.mk_right_injective q), tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  obtain ⟨hq, hpoint⟩ := idealResidueLatticeEquiv_spec 𝔪 A hAM r hr (q, l)
  change c (Ideal.Quotient.mk 𝔪.finitePart ((e (q, l)).val : 𝓞 K)) *
    f (mixedEmbedding K ((e (q, l)).val : K)) = _
  rw [hq, hpoint]

private theorem norm_residueTheta_phase (v z : mixedSpace K) :
    ‖cexp (2 * π * I * mixedInner K v z)‖ = 1 := by
  have h : 2 * (π : ℂ) * I * (mixedInner K v z : ℂ) =
      ((2 * π * mixedInner K v z : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The finite Fourier coefficient of a residue weight, in the shifted theta formula. -/
def residueThetaDualCoefficient (𝔪 : Modulus K) [Fintype (𝓞 K ⧸ 𝔪.finitePart)]
    (A : (Ideal (𝓞 K))⁰) (r : 𝓞 K ⧸ 𝔪.finitePart → A.val)
    (c : (𝓞 K ⧸ 𝔪.finitePart) → ℂ) (z : mixedSpace K) : ℂ :=
  ∑ q, c q * cexp (2 * π * I * mixedInner K (mixedEmbedding K ((r q).val : K)) z)

theorem norm_residueThetaDualCoefficient_le (𝔪 : Modulus K) [Fintype (𝓞 K ⧸ 𝔪.finitePart)]
    (A : (Ideal (𝓞 K))⁰) (r : 𝓞 K ⧸ 𝔪.finitePart → A.val)
    (c : (𝓞 K ⧸ 𝔪.finitePart) → ℂ) (z : mixedSpace K) :
    ‖residueThetaDualCoefficient 𝔪 A r c z‖ ≤ ∑ q, ‖c q‖ := by
  unfold residueThetaDualCoefficient
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_residueTheta_phase, mul_one]

/-- A finite residue weight times the harmonic Gaussian is summable on any integral ideal. -/
theorem summable_residue_mul_harmonic_mul_archGaussian
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (A : (Ideal (𝓞 K))⁰)
    (c : (𝓞 K ⧸ 𝔪.finitePart) → ℂ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    Summable fun a : A.val ↦ c (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
      (χ.harmonicFactor (mixedEmbedding K (a.val : K)) * archGaussian y (mixedEmbedding K (a.val : K))) := by
  let I := FractionalIdeal.mk0 K A
  let e := (integralIdealPointEquiv A).trans (idealLatticeEquiv I)
  have hG := e.summable_iff.mpr (χ.summable_harmonicFactor_mul_archGaussian (idealLattice K I) y hy)
  suffices h : Summable fun a : A.val ↦
      χ.harmonicFactor (mixedEmbedding K (a.val : K)) * archGaussian y (mixedEmbedding K (a.val : K)) by
    refine (h.norm.mul_left (∑ q, ‖c q‖)).of_norm_bounded fun a ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
  simpa only [Function.comp_def, e, Equiv.trans_apply, coe_idealLatticeEquiv,
    integralIdealPointEquiv_spec] using hG

open scoped Classical in
/-- Shifted Poisson summation over every residue coset, with the dual series collected
against its finite Fourier coefficient. -/
theorem tsum_ideal_residue_mul_harmonic_mul_archGaussian_poisson
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)]
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    (c : (𝓞 K ⧸ 𝔪.finitePart) → ℂ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
    (∑' a : A.val, c (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
      (χ.harmonicFactor (mixedEmbedding K (a.val : K)) * archGaussian y (mixedEmbedding K (a.val : K)))) =
      (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' z : mixedDual K L, residueThetaDualCoefficient 𝔪 A r c z *
          (χ.harmonicFactor z * archGaussian y⁻¹ z) := by
  let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
  let H : mixedDual K L → ℂ := fun z ↦ χ.harmonicFactor z * archGaussian y⁻¹ z
  let E : (𝓞 K ⧸ 𝔪.finitePart) → mixedDual K L → ℂ := fun q z ↦
    cexp (2 * π * I * mixedInner K (mixedEmbedding K ((r q).val : K)) z)
  let C : ℂ := (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
    (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
      ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ)
  have hH : Summable H := χ.summable_harmonicFactor_mul_archGaussian _ _
    fun w ↦ inv_pos.mpr (hy w)
  have hHE (q : 𝓞 K ⧸ 𝔪.finitePart) : Summable (fun z ↦ c q * (H z * E q z)) := by
    refine (hH.norm.mul_left ‖c q‖).of_norm_bounded fun z ↦ ?_
    simp only [norm_mul, E, norm_residueTheta_phase, mul_one, le_refl]
  let f : mixedSpace K → ℂ := fun x ↦ χ.harmonicFactor x * archGaussian y x
  change (∑' a : A.val, c (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
    f (mixedEmbedding K (a.val : K))) = C * _
  calc
    _ = ∑ q, c q * ∑' l : L, f (mixedEmbedding K ((r q).val : K) + (l : mixedSpace K)) :=
      tsum_ideal_eq_sum_residue_tsum_congruenceLattice 𝔪 A hAM r hr c f
        (summable_residue_mul_harmonic_mul_archGaussian χ A c hy)
    _ = ∑ q, c q * (C * ∑' z, H z * E q z) :=
      Finset.sum_congr rfl fun q _ ↦ congrArg (c q * ·)
        (χ.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual L y
          (mixedEmbedding K ((r q).val : K)))
    _ = C * ∑ q, ∑' z, c q * (H z * E q z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [tsum_mul_left]; ring
    _ = C * ∑' z : mixedDual K L, residueThetaDualCoefficient 𝔪 A r c z * H z := by
      rw [← Summable.tsum_finsetSum (fun q _ ↦ hHE q)]
      apply congrArg (C * ·)
      refine tsum_congr fun z ↦ ?_
      rw [residueThetaDualCoefficient, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- In a primitive presentation, the residue weight gives the exact twisted theta series,
including its constant term at the zero lattice point. -/
theorem heckeTheta_eq_tsum_residue_mul_harmonic_mul_archGaussian
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    χ.heckeTheta (FractionalIdeal.mk0 K A) y =
      ∑' a : A.val, χ.residueCharacter (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
        (χ.harmonicFactor (mixedEmbedding K (a.val : K)) *
          archGaussian y (mixedEmbedding K (a.val : K))) := by
  classical
  let I := FractionalIdeal.mk0 K A
  let e := integralIdealPointEquiv A
  let G : A.val → ℂ := fun a ↦ χ.primitive.finiteCharacterField (a.val : K) *
    χ.harmonicFactor (mixedEmbedding K (a.val : K)) * archGaussian y (mixedEmbedding K (a.val : K))
  let F : A.val → ℂ := fun a ↦ χ.residueCharacter (Ideal.Quotient.mk 𝔪.finitePart (a.val : 𝓞 K)) *
    (χ.harmonicFactor (mixedEmbedding K (a.val : K)) * archGaussian y (mixedEmbedding K (a.val : K)))
  have hG : Summable G := by
    simpa only [G, e, Function.comp_def, integralIdealPointEquiv_spec] using e.summable_iff.mpr
      (χ.summable_finiteCharacterField_mul_harmonicFactor_mul_archGaussian I hy)
  have hF : Summable F := summable_residue_mul_harmonic_mul_archGaussian χ A χ.residueCharacter hy
  have hFc : χ.primitive.finiteCharacterField = χ.finiteCharacterField :=
    Grossencharacter.finiteCharacterField_congr χ.toHeckeCharacter_primitive
      (congrArg Modulus.finitePart hcond)
  have hfinite : χ.toHeckeCharacter.finiteConductor = 𝔪.finitePart :=
    χ.finitePart_conductor.symm.trans (congrArg Modulus.finitePart hcond)
  have hzF : F 0 = χ.heckeEpsilon := by
    by_cases hm : 𝔪.finitePart = ⊤
    · have := Ideal.Quotient.subsingleton_iff.mpr hm
      have h01 : (0 : 𝓞 K ⧸ 𝔪.finitePart) = 1 := Subsingleton.elim _ _
      simp [F, h01, χ.harmonicFactor_zero_right, χ.heckeEpsilon_def, hfinite, hm]
    · have := Ideal.Quotient.nontrivial_iff.mpr hm
      simp [F, χ.heckeEpsilon_eq_zero_of_finiteConductor_ne_top (hfinite ▸ hm),
        χ.residueCharacter.map_nonunit not_isUnit_zero]
  have hzG : G 0 = 0 := by simp [G]
  have hfg (a : A.val) (ha : a ≠ 0) : F a = G a := by
    have ha' : (a.val : 𝓞 K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
    simp only [F, G, hFc, RingOfIntegers.coe_eq_algebraMap, χ.finiteCharacterField_algebraMap,
      χ.finiteCharacter_eq_residueCharacter ha', mul_assoc]
  calc
    _ = χ.heckeEpsilon + (∑' a, G a) :=
      (χ.heckeTheta_def I y).trans <| congrArg (χ.heckeEpsilon + ·)
        (e.tsum_eq (fun a : (I : Submodule (𝓞 K) K) ↦
          χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
            archGaussian y (mixedEmbedding K a))).symm
    _ = ∑' a, F a := by
      rw [hG.tsum_eq_add_tsum_ite 0, hF.tsum_eq_add_tsum_ite 0, hzG, hzF, zero_add]
      apply congrArg (χ.heckeEpsilon + ·)
      exact tsum_congr fun a ↦ by by_cases ha : a = 0 <;> simp [ha, hfg]

open scoped Classical in
/-- The primitive twisted theta series, expanded over the dual of its congruence lattice. -/
theorem heckeTheta_eq_residuePoisson
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
    χ.heckeTheta (FractionalIdeal.mk0 K A) y =
      (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' z : mixedDual K L, residueThetaDualCoefficient 𝔪 A r χ.residueCharacter z *
          (χ.harmonicFactor z * archGaussian y⁻¹ z) :=
  (heckeTheta_eq_tsum_residue_mul_harmonic_mul_archGaussian χ hcond A hy).trans
    (tsum_ideal_residue_mul_harmonic_mul_archGaussian_poisson χ A hAM r hr χ.residueCharacter hy)

open scoped Classical in
/-- After weighting the primitive theta series, the shifted Poisson formula splits into a
constant Fourier mode and the weighted nonzero dual lattice terms. -/
theorem weighted_heckeTheta_eq_residuePoisson
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
    let a : mixedSpace K → ℂ := residueThetaDualCoefficient 𝔪 A r χ.residueCharacter
    (χ.archWeight y : ℂ) * χ.heckeTheta (FractionalIdeal.mk0 K A) y =
      (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        (a 0 * χ.harmonicFactor 0 + weightedThetaNonzero χ (mixedDual K L) (fun z ↦ a z) y⁻¹) := by
  let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
  let a : mixedSpace K → ℂ := residueThetaDualCoefficient 𝔪 A r χ.residueCharacter
  let C : ℂ := (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
    (((√(archNorm y))⁻¹ : ℝ) : ℂ)
  let G : mixedDual K L → ℂ := fun z ↦ a z * (χ.harmonicFactor z * archGaussian y⁻¹ z)
  let P : ℂ := ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ)
  let H : ℂ := ∑' z : {z : mixedDual K L // z ≠ 0}, a z.val *
    χ.harmonicFactor z.val * archGaussian y⁻¹ z.val
  let Z : ℂ := a 0 * χ.harmonicFactor 0
  have hyinv (w : InfinitePlace K) : 0 < y⁻¹ w := inv_pos.mpr (hy w)
  have hG : Summable G := by
    let f : mixedDual K L → ℂ := fun z ↦ χ.harmonicFactor z * archGaussian y⁻¹ z
    have hf : Summable f := χ.summable_harmonicFactor_mul_archGaussian _ _ hyinv
    refine (hf.norm.mul_left (∑ q, ‖χ.residueCharacter q‖)).of_norm_bounded fun z ↦ ?_
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (norm_residueThetaDualCoefficient_le 𝔪 A r χ.residueCharacter z) (norm_nonneg _))
  have hsplit : (∑' z, G z) = Z + H := by
    rw [← hG.sum_add_tsum_subtype_compl {0}, Finset.sum_singleton]
    have hzero : G 0 = Z := by simp [G, Z]
    rw [hzero]
    apply congrArg (Z + ·)
    let e : {z : mixedDual K L // z ∉ ({0} : Finset _)} ≃ {z : mixedDual K L // z ≠ 0} :=
      Equiv.subtypeEquivRight fun z ↦ by simp
    exact (e.tsum_eq (fun z ↦ G z.val)).trans
      (tsum_congr fun z ↦ by simp only [G, mul_assoc])
  have hfactor : (χ.archWeight y : ℂ) * P = (χ.archWeight y⁻¹ : ℂ) := by
    change (χ.archWeight y : ℂ) *
      ((∏ w : InfinitePlace K, y⁻¹ w ^ χ.harmonicExponent w : ℝ) : ℂ) = _
    rw [← χ.archWeight_sq (y := y⁻¹) (fun w ↦ (hyinv w).le), ← Complex.ofReal_mul,
      Complex.ofReal_inj, χ.archWeight_inv]
    have hn := (χ.archWeight_pos hy).ne'
    field_simp
  have hZ : (χ.archWeight y⁻¹ : ℂ) * Z = Z := by
    by_cases hdeg : χ.harmonicDegree = 0
    · simp [Grossencharacter.archWeight_def, χ.harmonicExponent_eq_zero_of_harmonicDegree_eq_zero hdeg]
    · simp [Z, χ.harmonicFactor_zero_right, hdeg]
  have hP : χ.heckeTheta (FractionalIdeal.mk0 K A) y = C * P * ∑' z, G z :=
    heckeTheta_eq_residuePoisson χ hcond A hAM r hr hy
  simp only [weightedThetaNonzero_def]
  change (χ.archWeight y : ℂ) * χ.heckeTheta (FractionalIdeal.mk0 K A) y =
    C * (Z + (χ.archWeight y⁻¹ : ℂ) * H)
  calc
    _ = (χ.archWeight y : ℂ) * (C * P * ∑' z, G z) := congrArg ((χ.archWeight y : ℂ) * ·) hP
    _ = C * (((χ.archWeight y : ℂ) * P) * (Z + H)) := by rw [hsplit]; ring
    _ = _ := by rw [hfactor, mul_add, hZ]

/-- The Fourier coefficient at zero is the sum of the residue weights. -/
theorem residueThetaDualCoefficient_zero (𝔪 : Modulus K) [Fintype (𝓞 K ⧸ 𝔪.finitePart)]
    (A : (Ideal (𝓞 K))⁰) (r : 𝓞 K ⧸ 𝔪.finitePart → A.val)
    (c : (𝓞 K ⧸ 𝔪.finitePart) → ℂ) :
    residueThetaDualCoefficient 𝔪 A r c 0 = ∑ q, c q := by
  simp [residueThetaDualCoefficient, ← mixedInnerBilin_apply]

open scoped Classical in
/-- At small radius, the weighted primitive theta series minus its zero Fourier mode
is bounded by `u⁻¹/²` times a stretched exponential in the inverse radial variable. -/
theorem exists_norm_weighted_heckeTheta_sub_zeroMode_surfaceScale_le
    (χ : Grossencharacter K 𝔪) [Fintype (𝓞 K ⧸ 𝔪.finitePart)] (hcond : χ.conductor = 𝔪)
    (A : (Ideal (𝓞 K))⁰) (hAM : IsCoprime (A : Ideal (𝓞 K)) 𝔪.finitePart)
    (r : 𝓞 K ⧸ 𝔪.finitePart → A.val) (hr : ∀ q, Ideal.Quotient.mk 𝔪.finitePart (r q : 𝓞 K) = q)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) :
    let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
    let Z := (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
      (residueThetaDualCoefficient 𝔪 A r χ.residueCharacter 0 * χ.harmonicFactor 0)
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ D,
      ‖(χ.archWeight (surfaceScale x u) : ℂ) *
          χ.heckeTheta (FractionalIdeal.mk0 K A) (surfaceScale x u) -
          (((√u)⁻¹ : ℝ) : ℂ) * Z‖ ≤
        C * (√u)⁻¹ * Real.exp (-c * u ^ (-(Module.finrank ℚ K : ℝ)⁻¹)) := by
  let L := congruenceLattice 𝔪 (FractionalIdeal.mk0 K A)
  let a : mixedSpace K → ℂ := residueThetaDualCoefficient 𝔪 A r χ.residueCharacter
  let V : ℂ := (ZLattice.covolume (E := mixedSpace K) L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree
  let Z : ℂ := a 0 * χ.harmonicFactor 0
  have hb : 0 ≤ ∑ q, ‖χ.residueCharacter q‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨c, hc, C, hC, hdecay⟩ :=
    exists_norm_weightedThetaNonzero_inv_surfaceScale_le χ (mixedDual K L)
      (a := fun z ↦ a z) hb (fun z ↦ norm_residueThetaDualCoefficient_le 𝔪 A r χ.residueCharacter z) hD
  refine ⟨c, hc, ‖V‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hdecay, self_mem_nhdsWithin] with u hu hu0 x hx
  have hu_pos : 0 < u := hu0
  let y := surfaceScale x u
  let W := weightedThetaNonzero χ (mixedDual K L) (fun z ↦ a z) y⁻¹
  have hy : ∀ w, 0 < y w := surfaceScale_pos (mem_normOneSurface.mp (hD.subset hx)).1 hu_pos
  have hn : archNorm y = u := archNorm_surfaceScale_of_mem_normOneSurface (hD.subset hx) hu_pos.le
  have hθ : (χ.archWeight y : ℂ) * χ.heckeTheta (FractionalIdeal.mk0 K A) y =
      V * (((√(archNorm y))⁻¹ : ℝ) : ℂ) * (Z + W) :=
    weighted_heckeTheta_eq_residuePoisson χ hcond A hAM r hr hy
  change ‖(χ.archWeight y : ℂ) * χ.heckeTheta (FractionalIdeal.mk0 K A) y -
      (((√u)⁻¹ : ℝ) : ℂ) * (V * Z)‖ ≤ _
  calc
    _ = ‖V‖ * (√u)⁻¹ * ‖W‖ := by
      rw [hθ, hn, show V * (((√u)⁻¹ : ℝ) : ℂ) * (Z + W) -
          (((√u)⁻¹ : ℝ) : ℂ) * (V * Z) = V * (((√u)⁻¹ : ℝ) : ℂ) * W by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖V‖ * (√u)⁻¹ * (C * Real.exp (-c * u ^ (-(Module.finrank ℚ K : ℝ)⁻¹))) :=
      mul_le_mul_of_nonneg_left (hu x hx) (by positivity)
    _ = _ := by ring

end ERH
