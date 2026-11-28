# A Dedekind criterion from prime ideals

Fix a number field K. Tau Ceti's `primePsi K Set.univ x` sums log N𝔭
over all prime-ideal powers 𝔭ᵐ with m ≥ 1 and (N𝔭)ᵐ ≤ x, including
powers at ramified places. The coefficient identity
`LSeriesHasSum_primeVonMangoldtCoeff_univ` identifies its norm-regrouped
series with the negative logarithmic derivative of the Dedekind zeta
function on Re(s) > 1.

Write Eₖ(x) = ψₖ(x) − x. The Mellin integral of Eₖ(x) against x⁻ˢ⁻¹,
over x > 1, agrees there with −ζ′ₖ(s)/(s ζₖ(s)) − 1/(s − 1).
Tau Ceti's `hasLaplace_primePsi_sub_exp` proves this formula by partial
summation in logarithmic coordinates. If Eₖ(x) = Oₖ(xᵝ), the Mellin
integral is holomorphic on Re(s) > β. Punctured-germ uniqueness makes
it agree with the meromorphic error transform throughout that
half-plane. The error transform has no pole at 1 and has a simple
pole at every nonzero zero ρ of Dedekind zeta, with residue −m/ρ
for multiplicity m.

If the error bound holds at β = 1/2 + ε for every ε > 0, any zero
in the right half of the critical strip would lie to the right of
one of these exponents. The completed Dedekind functional equation
reflects zeros in the left half into the right half. The bound is an
explicit hypothesis for each fixed K and ε.
[Lean criterion](../src/ERH/DedekindPrimeCriterion.lean)

Over ℚ, the hypothesis is exactly the corresponding bound for the
classical Chebyshev function ψ(x), by `TauCeti.primePsi_rat_univ`.
[Rational specialization](ERHDedekindPrimeCriterionChecks.lean)
