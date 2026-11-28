module

public import ERH.RayHeckeContinuation
public import TauCeti.Analysis.LaplaceTransform.Meromorphic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.RemainderMellin
import TauCeti.Analysis.Meromorphic.Order

/-! # A one-sided Riesz criterion with a zero-free auxiliary twist -/

public section

open Complex Filter Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions

namespace ERH

/-- In the strip to the right of `β`, a one-sided bound for a difference of first Riesz
remainders excludes zeros of the original meromorphic function. The auxiliary function
must be analytic and nonzero only in the rectangle through the height of the test point. -/
theorem ne_zero_of_twistedRieszRemainder_le {L T : ℂ → ℂ} (hL : Meromorphic L)
    (hT : Meromorphic T) {R : ℝ → ℝ} {β C : ℝ} (hβ : 0 ≤ β)
    (hbound : ∀ᶠ y in atTop, R y ≤ C * y ^ β)
    (htransform : ∀ s : ℂ, 1 < s.re →
      HasLaplace (fun u ↦ (R (Real.exp u) : ℂ)) s
        (rieszRemainderMellin L s - rieszRemainderMellin T s))
    (hregular : ∀ s : ℂ, β < s.re → s.re < 1 →
      AnalyticAt ℂ L s ∧ meromorphicOrderAt L s ≠ ⊤)
    {ρ : ℂ} (hρ₀ : β < ρ.re) (hρ₁ : ρ.re < 1)
    (hbox : ∀ s : ℂ, β < s.re → s.re < 1 → |s.im| ≤ |ρ.im| →
      AnalyticAt ℂ T s ∧ T s ≠ 0) : L ρ ≠ 0 := by
  let A := rieszRemainderMellin L
  let B := rieszRemainderMellin T
  let F : ℂ → ℂ := fun z ↦ A z - B z
  have haux (s : ℂ) (hs : β < s.re) (hs₁ : s.re < 1) (ht : |s.im| ≤ |ρ.im|) :
      AnalyticAt ℂ B s := by
    have h₀ : s ≠ 0 := ne_zero_of_re_pos (hβ.trans_lt hs)
    have h₁ : s ≠ 1 := by rintro rfl; simp at hs₁
    obtain ⟨ha, hne⟩ := hbox s hs hs₁ ht
    exact (hT.rieszRemainderMellin_eq_and_analyticAt h₀ h₁ ha hne).2
  have horders {s : ℂ} (ha : AnalyticAt ℂ B s) :
      0 ≤ meromorphicOrderAt F s ↔ 0 ≤ meromorphicOrderAt A s := by
    have h := ha.meromorphicOrderAt_fun_sub_nonneg_iff (F := A)
    rw [show (fun z ↦ B z - A z) = fun z ↦ -F z from funext (fun z ↦ (neg_sub _ _).symm),
      ← meromorphicOrderAt_fun_neg] at h
    exact h
  obtain ⟨u₀, hg⟩ := exists_ae_le_exp_of_eventually_le_rpow hbound
  have hF : MeromorphicOn F {s | β < s.re} :=
    ((meromorphicNFOn_rieszRemainderMellin L).meromorphicOn.sub
      (meromorphicNFOn_rieszRemainderMellin T).meromorphicOn).mono_set (subset_univ _)
  have hsign (x : ℝ) (hx : x ∈ Ioc β 1) (hp : meromorphicOrderAt F (x : ℂ) < 0) :
      0 ≤ (meromorphicTrailingCoeffAt F (x : ℂ)).re := by
    obtain hlt | rfl := hx.2.lt_or_eq
    · have hx₀ : β < (x : ℂ).re := by simpa using hx.1
      have hx₁ : (x : ℂ).re < 1 := by simpa using hlt
      have ha := haux x hx₀ hx₁ (by simp)
      have hpA := not_le.mp ((horders ha).not.mp hp.not_ge)
      have hltAB := hpA.trans_le ha.meromorphicOrderAt_nonneg
      have hcoef := ha.meromorphicAt.meromorphicTrailingCoeffAt_fun_sub_eq_left_of_lt hltAB
      change meromorphicTrailingCoeffAt F (x : ℂ) = _ at hcoef
      obtain ⟨hLa, hfin⟩ := hregular x hx₀ hx₁
      have h₀ : (x : ℂ) ≠ 0 := ne_zero_of_re_pos (hβ.trans_lt hx₀)
      have h₁ : (x : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
      have hn := (hL.meromorphicOrderAt_rieszRemainderMellin_neg_iff h₀ h₁ hfin).mp hpA
      obtain ⟨c, hc, hvalue⟩ :=
        hL.exists_pos_meromorphicTrailingCoeffAt_rieszRemainderMellin (hβ.trans_lt hx.1) hlt
          hfin (lt_of_le_of_ne hLa.meromorphicOrderAt_nonneg hn.symm)
      rw [hcoef, hvalue, ofReal_re]
      exact hc.le
    · exact (hp.not_ge ((hL.analyticAt_rieszRemainderMellin_one.sub
        hT.analyticAt_rieszRemainderMellin_one).meromorphicOrderAt_nonneg)).elim
  have hp := (hasLaplace_toMeromorphicNFOn_of_ae_le_exp hg hF htransform hsign).1 ρ hρ₀
  have hpA := (horders (haux ρ hρ₀ hρ₁ le_rfl)).mp hp
  obtain ⟨ha, hfin⟩ := hregular ρ hρ₀ hρ₁
  have h₀ : ρ ≠ 0 := ne_zero_of_re_pos (hβ.trans_lt hρ₀)
  have h₁ : ρ ≠ 1 := by rintro rfl; simp at hρ₁
  intro hz
  have hpos := ha.meromorphicOrderAt_pos_iff_eq_zero.mpr hz
  exact hpA.not_gt ((hL.meromorphicOrderAt_rieszRemainderMellin_neg_iff h₀ h₁ hfin).mpr hpos.ne')

/-- For ray class characters, holomorphy and finiteness of order follow from the
canonical continuation. The auxiliary character and the real remainder are explicit inputs. -/
theorem heckeLFunctionC_ne_zero_of_twistedRieszRemainder_le
    {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}
    (η : RayClassCharacter 𝔪) (ξ : RayClassCharacter 𝔫) {R : ℝ → ℝ} {β C : ℝ} (hβ : 0 ≤ β)
    (hbound : ∀ᶠ y in atTop, R y ≤ C * y ^ β)
    (htransform : ∀ s : ℂ, 1 < s.re →
      HasLaplace (fun u ↦ (R (Real.exp u) : ℂ)) s
        (rieszRemainderMellin (heckeLFunctionC η) s -
          rieszRemainderMellin (heckeLFunctionC ξ) s))
    {ρ : ℂ} (hρ₀ : β < ρ.re) (hρ₁ : ρ.re < 1)
    (hbox : ∀ s : ℂ, β < s.re → s.re < 1 → |s.im| ≤ |ρ.im| →
      heckeLFunctionC ξ s ≠ 0) : heckeLFunctionC η ρ ≠ 0 := by
  have hana {𝔞 : Modulus K} (θ : RayClassCharacter 𝔞) (s : ℂ) (hs : β < s.re) (hs₁ : s.re < 1) :
      AnalyticAt ℂ (heckeLFunctionC θ) s :=
    analyticAt_heckeLFunctionC θ (hβ.trans_lt hs) (by rintro rfl; simp at hs₁)
  exact ne_zero_of_twistedRieszRemainder_le
    (meromorphicOn_univ.mp (meromorphicNFOn_heckeLFunctionC η).meromorphicOn)
    (meromorphicOn_univ.mp (meromorphicNFOn_heckeLFunctionC ξ).meromorphicOn)
    hβ hbound htransform
    (fun s hs hs₁ ↦ ⟨hana η s hs hs₁, meromorphicOrderAt_heckeLFunctionC_ne_top η s⟩)
    hρ₀ hρ₁ (fun s hs hs₁ hh ↦ ⟨hana ξ s hs hs₁, hbox s hs hs₁ hh⟩)

end ERH
