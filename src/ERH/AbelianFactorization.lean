module

public import ERH.AbelianArtin
public import ERH.RayHeckeContinuation
public import TauCeti.GroupTheory.FiniteAbelian.EulerFactor
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup

/-! # Relative abelian factorization of Dedekind zeta functions -/

public noncomputable section

open IsDedekindDomain Ideal NumberField Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField IsMulCommutative Pointwise

namespace ERH

section LocalFactors

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- The order of the Frobenius class modulo inertia is the residue degree, including at a
ramified finite prime. -/
theorem orderOf_frobenius_inertiaQuotient (Q : HeightOneSpectrum (𝓞 L)) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q.asIdeal) :
    orderOf (QuotientGroup.mk' (Q.asIdeal.inertia Gal(L/K)) σ) =
      Q.asIdeal.inertiaDeg (𝓞 K) := by
  let G := Gal(L/K)
  let I := Q.asIdeal.inertia G
  let D := MulAction.stabilizer G Q.asIdeal
  let ID := Q.asIdeal.inertia D
  let ρ : D := ⟨σ, hσ.mem_stabilizer⟩
  let j : (D ⧸ ID) →* (G ⧸ I) := QuotientGroup.map ID I D.subtype le_rfl
  have hj : Function.Injective j :=
    (QuotientGroup.map_injective_iff ID I D.subtype le_rfl).2 le_rfl
  have hjρ : j (ρ : D ⧸ ID) = QuotientGroup.mk' I σ :=
    QuotientGroup.map_mk ID I D.subtype le_rfl ρ
  let e := Ideal.Quotient.stabilizerQuotientInertiaEquiv G (Q.asIdeal.under (𝓞 K)) Q.asIdeal
  have heρ : e (ρ : D ⧸ ID) =
      Ideal.Quotient.stabilizerHom Q.asIdeal (Q.asIdeal.under (𝓞 K)) G ρ :=
    Ideal.Quotient.stabilizerQuotientInertiaEquiv_mk G (Q.asIdeal.under (𝓞 K)) Q.asIdeal ρ
  calc
    orderOf (QuotientGroup.mk' I σ) = orderOf (ρ : D ⧸ ID) := hjρ ▸ orderOf_injective j hj _
    _ = orderOf (e (ρ : D ⧸ ID)) := (e.orderOf_eq _).symm
    _ = Q.asIdeal.inertiaDeg (𝓞 K) := heρ ▸
      Ideal.orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q.asIdeal hσ

/-- At every finite prime, the characters of the inertia quotient give the local Euler
denominators of the extension. -/
theorem abelian_localEulerFactor
    (p : HeightOneSpectrum (𝓞 K)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver p.asIdeal] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q.asIdeal) (s : ℂ) :
    (∏ χ : (Gal(L/K) ⧸ Q.asIdeal.inertia Gal(L/K)) →* ℂˣ,
      (1 - (χ (QuotientGroup.mk' (Q.asIdeal.inertia Gal(L/K)) σ) : ℂ) *
        (p.asIdeal.absNorm : ℂ) ^ (-s))) =
    ∏ P ∈ primesOverFinset p.asIdeal (𝓞 L), (1 - (P.absNorm : ℂ) ^ (-s)) := by
  classical
  let G := Gal(L/K)
  let I := Q.asIdeal.inertia G
  let f := orderOf (QuotientGroup.mk' I σ)
  have hf : 0 < f := orderOf_pos _
  have hdegree : f = Q.asIdeal.inertiaDeg (𝓞 K) := orderOf_frobenius_inertiaQuotient Q hσ
  have hcount := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := G) p.asIdeal Q.asIdeal
  rw [← hdegree, ← I.index_mul_card] at hcount
  have hcount' : (p.asIdeal.primesOver (𝓞 L)).ncard * f = Nat.card (G ⧸ I) := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := I))
    calc
      _ = (p.asIdeal.primesOver (𝓞 L)).ncard * Nat.card I * f := by ac_rfl
      _ = _ := hcount
  have hcard : (primesOverFinset p.asIdeal (𝓞 L)).card = Nat.card (G ⧸ I) / f := by
    rw [← Set.ncard_coe_finset, coe_primesOverFinset p.ne_bot, ← hcount', Nat.mul_div_cancel _ hf]
  have : NeZero (Monoid.exponent (G ⧸ I)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  change (∏ χ : (G ⧸ I) →* ℂˣ,
    (1 - (χ (QuotientGroup.mk' I σ) : ℂ) * (p.asIdeal.absNorm : ℂ) ^ (-s))) = _
  rw [CommGroup.prod_one_sub_monoidHom_mul (R := ℂ) (QuotientGroup.mk' I σ),
    ← hcard, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  obtain ⟨hprime, hover⟩ := (mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hP
  have : P.IsPrime := hprime
  have : P.LiesOver p.asIdeal := hover
  have hPdegree : P.inertiaDeg (𝓞 K) = f :=
    (Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal P G).symm.trans
      ((Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q.asIdeal G).trans hdegree.symm)
  rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal P, hPdegree, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul p.asIdeal.absNorm f (-s),
    Complex.cpow_nat_mul (p.asIdeal.absNorm : ℂ) f (-s)]

/-- Characters of a quotient are the characters of the ambient group trivial on the
quotienting subgroup. -/
def inertiaQuotientCharacterEquiv {G : Type*} [CommGroup G] (I : Subgroup G) :
    ((G ⧸ I) →* ℂˣ) ≃ {χ : G →* ℂˣ // I ≤ χ.ker} where
  toFun χ := ⟨χ.comp (QuotientGroup.mk' I), by
    intro g hg
    change χ (QuotientGroup.mk' I g) = 1
    rw [show QuotientGroup.mk' I g = 1 from (QuotientGroup.eq_one_iff g).mpr hg, map_one]⟩
  invFun χ := QuotientGroup.lift I χ.val χ.property
  left_inv χ := MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl
  right_inv χ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)

open scoped Classical in
/-- The local product may equivalently be taken over all characters, with trivial factors for
characters that are nontrivial on inertia. -/
theorem abelian_localEulerFactor_full
    (p : HeightOneSpectrum (𝓞 K)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver p.asIdeal] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q.asIdeal) (s : ℂ) :
    (∏ χ : Gal(L/K) →* ℂˣ, if Q.asIdeal.inertia Gal(L/K) ≤ χ.ker then
      (1 - (χ σ : ℂ) * (p.asIdeal.absNorm : ℂ) ^ (-s)) else 1) =
    ∏ P ∈ primesOverFinset p.asIdeal (𝓞 L), (1 - (P.absNorm : ℂ) ^ (-s)) := by
  classical
  let I := Q.asIdeal.inertia Gal(L/K)
  let characterFactor (χ : Gal(L/K) →* ℂˣ) : ℂ :=
    1 - (χ σ : ℂ) * (p.asIdeal.absNorm : ℂ) ^ (-s)
  let : Fintype {χ : Gal(L/K) →* ℂˣ // I ≤ χ.ker} := Fintype.ofFinite _
  change (∏ χ : Gal(L/K) →* ℂˣ, if I ≤ χ.ker then characterFactor χ else 1) = _
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_subtype (p := fun χ : Gal(L/K) →* ℂˣ ↦ I ≤ χ.ker) _ (by simp)]
  exact (inertiaQuotientCharacterEquiv I).prod_comp (fun χ ↦ characterFactor χ.val) |>.symm.trans
    (abelian_localEulerFactor p Q hσ s)

end LocalFactors

section GlobalProduct

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- Above a fixed base prime, the upper finite places are exactly the finite set of primes
over the corresponding ideal. -/
private def primeFiberEquiv (v : HeightOneSpectrum (𝓞 K)) :
    {w : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w = v} ≃
      {P // P ∈ primesOverFinset v.asIdeal (𝓞 L)} where
  toFun w := ⟨w.val.asIdeal, (mem_primesOverFinset_iff v.ne_bot (𝓞 L)).2
    ⟨w.val.isPrime, (liesOver_iff _ _).2 (congrArg HeightOneSpectrum.asIdeal w.property).symm⟩⟩
  invFun P :=
    have hP := (mem_primesOverFinset_iff v.ne_bot (𝓞 L)).1 P.property
    letI : P.val.LiesOver v.asIdeal := hP.2
    ⟨⟨P.val, hP.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.val⟩,
      HeightOneSpectrum.ext hP.2.over.symm⟩
  left_inv _ := Subtype.ext (HeightOneSpectrum.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The absolutely convergent Dedekind zeta Euler product grouped by finite places of a
base number field. -/
theorem dedekindZeta_hasProd_relative (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ P ∈ primesOverFinset v.asIdeal (𝓞 L), (1 - (P.absNorm : ℂ) ^ (-s))⁻¹)
      (dedekindZeta L s) := by
  have h := (Equiv.sigmaFiberEquiv (HeightOneSpectrum.under (𝓞 K))).hasProd_iff.mpr
    (TauCeti.dedekindZeta_eulerProduct_hasProd (K := L) hs)
  apply HasProd.sigma h
  intro v
  exact (primeFiberEquiv (L := L) v).hasProd_iff.mpr
    ((primesOverFinset v.asIdeal (𝓞 L)).hasProd (fun P ↦ (1 - (P.absNorm : ℂ) ^ (-s))⁻¹))

variable [IsAbelianGalois K L]

open Classical in
/-- The exact finite Euler factors for a relative abelian extension, including at
its ramified base primes. -/
theorem prod_eulerFactor_primitiveArtin (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (∏ ψ : Gal(L/K) →* ℂˣ, (1 -
      (primitiveArtinRayCharacter ψ).toMultiplicativeIdealWeight v.asIdeal *
        (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) =
      ∏ P ∈ primesOverFinset v.asIdeal (𝓞 L), (1 - (P.absNorm : ℂ) ^ (-s))⁻¹ := by
  obtain ⟨P, hP, hPO⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  let Q : HeightOneSpectrum (𝓞 L) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : Q.asIdeal.LiesOver v.asIdeal := hPO
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q.asIdeal Q.ne_bot
  simp only [Finset.prod_inv_distrib]
  apply congrArg Inv.inv
  have hweights (ψ : Gal(L/K) →* ℂˣ) :
      1 - (primitiveArtinRayCharacter ψ).toMultiplicativeIdealWeight v.asIdeal *
          (v.asIdeal.absNorm : ℂ) ^ (-s) =
        if Q.asIdeal.inertia Gal(L/K) ≤ ψ.ker then
          1 - (ψ σ : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1 := by
    rw [primitiveRayCharacter_artin_weight ψ v Q hσ]
    split <;> simp [*]
  simp_rw [hweights]
  exact abelian_localEulerFactor_full v Q hσ s

/-- A ray character's Euler product on the half-plane of absolute convergence, with the
inverse denominator written using the negative power of the prime norm. -/
theorem rayClassCharacter_hasProd_eulerFactor {𝔪 : Modulus K} (η : RayClassCharacter 𝔪)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      (1 - η.toMultiplicativeIdealWeight v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (LSeries (normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction) s) := by
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re η.toUnitaryIdealWeight hs
  simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    RayClassCharacter.val_toUnitaryIdealWeight] at hsum ⊢
  simpa only [div_eq_mul_inv, Complex.cpow_neg] using
    η.toMultiplicativeIdealWeight.hasProd_eulerFactor hsum

open Classical in
/-- On the half-plane of absolute convergence, the Dedekind zeta function of the top field is
exactly the product of the primitive Hecke series attached to the Galois characters. -/
theorem dedekindZeta_eq_prod_primitiveArtinSeries (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta L s =
      ∏ ψ : Gal(L/K) →* ℂˣ,
        LSeries (normCoeff K
          (primitiveArtinRayCharacter ψ).toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  have hζ := dedekindZeta_hasProd_relative (K := K) (L := L) s hs
  have h := hasProd_prod (s := Finset.univ) fun (ψ : Gal(L/K) →* ℂˣ) _ ↦
    rayClassCharacter_hasProd_eulerFactor (primitiveArtinRayCharacter ψ) s hs
  simp_rw [prod_eulerFactor_primitiveArtin] at h
  exact hζ.unique h

end GlobalProduct

section ContinuedProduct

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- The primitive ray class bundle attached to an Artin character at its conductor. -/
abbrev primitiveArtinBundle (ψ : Gal(L/K) →* ℂˣ) : PrimitiveRayClassCharacter K :=
  ⟨_, primitiveArtinRayCharacter ψ, primitiveRayCharacter_isPrimitive _ _⟩

/-- The trivial Galois character gives the trivial primitive bundle of conductor one. -/
@[simp] theorem primitiveArtinBundle_one :
    primitiveArtinBundle (1 : Gal(L/K) →* ℂˣ) = 1 := by
  let χ := artinHeckeCharacter (1 : Gal(L/K) →* ℂˣ)
  have hχ : χ = 1 := by
    ext c : 1
    rw [artinHeckeCharacter_apply]
    rfl
  let η : RayClassCharacter (Modulus.one K) := 1
  let h := artinHeckeCharacter_isFiniteOrder (1 : Gal(L/K) →* ℂˣ)
  let b : PrimitiveRayClassCharacter K :=
    ⟨χ.conductor h, primitiveRayCharacter χ h, primitiveRayCharacter_isPrimitive χ h⟩
  have hη : HeckeCharacter.ofRayClassCharacter _ η = χ := (map_one _).trans hχ.symm
  have hv : b.conductor ∣ Modulus.one K :=
    (HeckeCharacter.conductor_dvd_iff h).mpr ⟨η, hη⟩
  have hb : PrimitiveRayClassCharacter.of η = b := by
    apply PrimitiveRayClassCharacter.of_eq_iff.mpr
    refine ⟨hv, ?_⟩
    apply HeckeCharacter.ofRayClassCharacter_injective
    change HeckeCharacter.ofRayClassCharacter _ ((primitiveRayCharacter χ h).induced hv) = _
    rw [HeckeCharacter.ofRayClassCharacter_induced, ofRayClassCharacter_primitiveRayCharacter, hη]
  exact hb.symm.trans PrimitiveRayClassCharacter.of_one

/-- The primitive ray class bundle detects triviality of the Galois character. -/
@[simp] theorem primitiveArtinBundle_eq_one_iff (ψ : Gal(L/K) →* ℂˣ) :
    primitiveArtinBundle ψ = 1 ↔ ψ = 1 := by
  refine ⟨fun h ↦ orderOf_eq_one_iff.mp ?_, fun h ↦ h ▸ primitiveArtinBundle_one⟩
  have he := congrArg (fun b : PrimitiveRayClassCharacter K ↦ orderOf b.character) h
  change orderOf (primitiveArtinRayCharacter ψ) = orderOf (1 : PrimitiveRayClassCharacter K).character
    at he
  simpa only [orderOf_primitiveArtinRayCharacter, PrimitiveRayClassCharacter.character_one,
    orderOf_one] using he

/-- The trivial primitive factor in the convergent Euler product is the base zeta series. -/
theorem LSeries_primitiveArtin_one (s : ℂ) :
    LSeries (normCoeff K
      (primitiveArtinRayCharacter (1 : Gal(L/K) →* ℂˣ)).toUnitaryIdealWeight.toIdealArithmeticFunction)
        s = dedekindZeta K s := by
  let b := primitiveArtinBundle (1 : Gal(L/K) →* ℂˣ)
  change LSeries (normCoeff K b.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s = _
  rw [show b = 1 from primitiveArtinBundle_one, PrimitiveRayClassCharacter.character_one,
    RayClassCharacter.toUnitaryIdealWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_one]
  exact (dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- The continued trivial primitive factor is the continued base zeta function. -/
theorem heckeLFunctionC_primitiveArtin_one :
    heckeLFunctionC (primitiveArtinRayCharacter (1 : Gal(L/K) →* ℂˣ)) = dedekindZetaC K := by
  let b := primitiveArtinBundle (1 : Gal(L/K) →* ℂˣ)
  change heckeLFunctionC b.character = _
  rw [show b = 1 from primitiveArtinBundle_one, PrimitiveRayClassCharacter.character_one,
    heckeLFunctionC_one_modulus_one]

open Classical in
/-- Meromorphic uniqueness gives the relative abelian product wherever the factors and
the top-field zeta function are analytic. -/
theorem dedekindZetaC_eq_prod_primitiveArtin_of_analyticAt
    {s : ℂ} (hs : s ≠ 1)
    (hhol : ∀ ψ : Gal(L/K) →* ℂˣ, AnalyticAt ℂ (heckeLFunctionC (primitiveArtinRayCharacter ψ)) s) :
    dedekindZetaC L s = ∏ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s := by
  let F : ℂ → ℂ :=
    fun z ↦ ∏ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) z
  have hFm : Meromorphic F := meromorphicOn_univ.mp
    (MeromorphicOn.fun_prod fun ψ _ ↦ (meromorphicNFOn_heckeLFunctionC
      (primitiveArtinRayCharacter ψ)).meromorphicOn)
  have hEq : EqOn (dedekindZetaC L) F {z | 1 < z.re} := by
    intro z hz
    change dedekindZetaC L z = ∏ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) z
    rw [dedekindZetaC_eq_dedekindZeta L hz, dedekindZeta_eq_prod_primitiveArtinSeries (K := K) z hz]
    exact Finset.prod_congr rfl fun ψ _ ↦
      (heckeLFunctionC_eq_LSeries_of_hasHeckeContinuation _
        (hasHeckeContinuation_of_isPrimitive _ (primitiveRayCharacter_isPrimitive _ _)) hz).symm
  exact eq_of_meromorphic_of_eqOn_halfPlane (meromorphic_dedekindZetaC L) hFm hEq
    (analyticAt_dedekindZetaC L hs) (Finset.analyticAt_fun_prod _ fun ψ _ ↦ hhol ψ)

open Classical in
/-- The relative abelian product holds throughout the open right half-plane away from one. -/
theorem dedekindZetaC_eq_prod_primitiveArtin {s : ℂ} (h₀ : 0 < s.re) (hs : s ≠ 1) :
    dedekindZetaC L s = ∏ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s :=
  dedekindZetaC_eq_prod_primitiveArtin_of_analyticAt hs fun ψ ↦
    analyticAt_heckeLFunctionC_of_isPrimitive (primitiveArtinRayCharacter ψ)
      (primitiveRayCharacter_isPrimitive _ _) h₀ hs

open Classical in
/-- The base zeta function is the trivial factor in the continued relative abelian product. -/
theorem dedekindZetaC_eq_mul_prod_nontrivialArtin {s : ℂ} (h₀ : 0 < s.re) (hs : s ≠ 1) :
    dedekindZetaC L s = dedekindZetaC K s *
      ∏ ψ ∈ Finset.univ.erase (1 : Gal(L/K) →* ℂˣ), heckeLFunctionC (primitiveArtinRayCharacter ψ) s := by
  rw [dedekindZetaC_eq_prod_primitiveArtin (K := K) h₀ hs,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Gal(L/K) →* ℂˣ)),
    heckeLFunctionC_primitiveArtin_one]

open Classical in
/-- At a point of the open strip, zeros transfer in both directions between the zeta function
and its primitive Hecke factors, including at simultaneous zeros. -/
theorem dedekindZetaC_eq_zero_iff_exists_primitiveArtin_zero
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    dedekindZetaC L s = 0 ↔ ∃ ψ : Gal(L/K) →* ℂˣ, heckeLFunctionC (primitiveArtinRayCharacter ψ) s = 0 := by
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  rw [dedekindZetaC_eq_prod_primitiveArtin (K := K) h₀ hs, Finset.prod_eq_zero_iff]
  simp

/-- In the open strip a zero of either the base zeta function or any nontrivial factor
is a zero of the top zeta function. This also applies to simultaneous zeros. -/
theorem dedekindZetaC_eq_zero_iff_base_or_nontrivialArtin_zero
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    dedekindZetaC L s = 0 ↔ dedekindZetaC K s = 0 ∨
      ∃ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 ∧ heckeLFunctionC (primitiveArtinRayCharacter ψ) s = 0 := by
  classical
  have hs : s ≠ 1 := by rintro rfl; simp at h₁
  rw [dedekindZetaC_eq_mul_prod_nontrivialArtin (K := K) h₀ hs, mul_eq_zero,
    Finset.prod_eq_zero_iff]
  simp

end ContinuedProduct

end ERH
