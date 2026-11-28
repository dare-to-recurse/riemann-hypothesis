import ERH.DedekindPrimeCriterion
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat

/-! The Dedekind prime-ideal premise over ℚ is the classical Chebyshev error bound. -/

open Filter
open scoped Asymptotics

example
    (h : ∀ ε > (0 : ℝ),
      (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε)) :
    ERH.ExtendedRiemannHypothesis ℚ :=
  ERH.extendedRiemannHypothesis_of_primePsi_sub_isBigO ℚ
    (by simpa only [TauCeti.primePsi_rat_univ] using h)
