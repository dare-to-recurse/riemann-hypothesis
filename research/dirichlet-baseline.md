# Inherited Dirichlet proof baseline

This audit covers [issue #2](https://github.com/dare-to-recurse/riemann-hypothesis/issues/2).
The starting `devel` revision is `cca2ab5f111b1497cd5303d7a0be4b3248cbb4cd`.
The checkout was clean and had no `.lake` build artifacts at the start.

| Build input | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Tau Ceti | `2a9233e5be32675476ae438bef6f6dd4ba93eb64` |

## Verification commands

Run from the repository root with the pinned toolchain.

```sh
python3 -I scripts/tests/test_ci_cache_baseline.py
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json
```

| Check | Result |
| --- | --- |
| Cache baseline selection tests | All five passed. |
| `lake exe cache get` | Passed with network access outside the default execution sandbox. Restored 802 project modules from the record for build inputs matching `7fbd6b29088aa33ec2141494a0b7101098acce71`, with SHA-256 checks and `lake build --no-build`. |
| `lake build` | Passed with the restored cache. Inherited linter warnings were replayed. No default build module reported `sorry`. |
| `lake env lean scripts/PrintAxioms.lean` | All five declarations printed exactly `[propext, Classical.choice, Quot.sound]`. |
| Comparator with nanoda | The default execution sandbox blocked Comparator's nested `bwrap` network namespace. Outside that sandbox, Comparator built both targets, matched all five statements, and passed the axiom check. Nanoda and Lean's kernel both accepted the solution. Comparator exited with status 0. |

The first cache restore and the first `lake build` stopped during dependency
resolution because the default execution sandbox could not resolve `github.com`.
Lean LSP source lookup located `New.grh`. Its elaboration requests could not
start at the time because the MCP process could not locate `lake` on its `PATH`.
A later MCP probe ran `lake --version` and reported the pinned Lean `4.37.0-rc1`.
The exact types below were checked with `lake env lean` and `#check`.

[`Challenge.lean`](../Challenge.lean) imports the independent Mathlib-only
[`Statements`](../src/Statements.lean) and supplies the five reference types.
The build workflow runs the axiom printout and compares it with the exact list
`[propext, Classical.choice, Quot.sound]` for each theorem. The separate
[`comparator.json`](../comparator.json) compares `Challenge` with `Main`, with
nanoda enabled. A cache restore establishes availability of build artifacts.
The axiom printout, statement comparison, and kernel replay are distinct checks.

## From the public theorem to the criterion

1. [`LFunction_eq_zero_re`](../src/Main.lean#L22) applies
   `New.zeros_on_line New.grh`. The [reflection step](../src/New/Main.lean#L33)
   uses `DirichletCharacter.zeroFreeRightOf_one_half_LFunction_iff_re_eq_one_half`,
   `TauCeti.zeroFreeRightOf_iff`, and the pointwise positive-order criterion
   `DirichletCharacter.meromorphicOrderAt_LFunction_pos_iff`. The half-plane
   statement explicitly excludes the principal character at `1`.
2. [`New.grh`](../src/New/Reduction/OneSidedBound.lean#L249) handles `ρ = 1`
   for nonprincipal characters via `DirichletCharacter.LFunction_ne_zero_of_one_le_re`.
   Otherwise it chooses `1/2 < β < Re ρ`, raises the modulus from `q` to
   `q₀ = 18480 q`, and supplies the criterion's bound with
   `ε = β - 1/2` in the class `d₀ = q₀/2 - 1`. `LFunction_changeLevel`
   expresses the induced L-function as the original times a finite Euler product.
   Nonvanishing of the product gives nonvanishing of the original factor.
3. The [criterion](../src/New/Reduction/Zeros/Criterion.lean#L41) chooses one
   prime `d` in that unit class whose quadratic twists are all nonvanishing on
   `β ≤ Re s`, `|Im s| ≤ |Im ρ|`. The twist lemma uses Jacobi-symbol
   cancellation in a zero-density bound and the divergence of the rational
   prime progression sum. Separately, character orthogonality on `(ZMod q₀)ˣ`
   expresses the log derivative of the weighted prime sum as a difference of
   averages for untwisted and twisted characters. Its weights are
   `Λ(n) · 1_{n ≡ 1 mod q₀} · (1 - (n/d))`.
   [PrimeError](../src/New/Reduction/Zeros/PrimeError.lean#L279)
4. With twisted orders zero, the strip residue of the transform is the sum
   of untwisted zero orders divided by `φ(q₀) s (1 - s)`. This has nonnegative
   real part for real `β < s < 1`. The untwisted entire functions are nonzero
   on the real ray `s ≥ 1`, so the residue also vanishes there. The one-sided
   bound lets `New.IsPolar.landau` force the residue at `ρ` to vanish.
   Nonnegative multiplicities then force the order of each `entireL ψ` at `ρ`
   to be zero. Away from `1`, removing the principal pole does not change
   whether the function vanishes. [Residue argument](../src/New/Reduction/Zeros/Criterion.lean#L58)

The first arithmetic step in this backward trace is the criterion's simultaneous
choice of `d`, together with the character orthogonality needed to extract the
untwisted orders. An arbitrary-base version of this route needs a prime-ideal
transform with the corresponding residue formula and either suitable twist
nonvanishing or an independent way to establish the residue sign and detect
the target zero. The general Landau lemma accepts these inputs directly.

## From the remainder bound to the lattice comparison

[`New.eventually_primeRemainder_le_mul_rpow`](../src/New/Reduction/OneSidedBound.lean#L213)
passes from integer bounds to real cutoffs by comparing the remainder with its
value at the natural floor. The integer argument chooses admissible `D` for
every sufficiently large `x`, with `√x ≤ D.m`, `D.logB ≤ 2 x^ε`, and
`x^(ε/12) ≤ D.logX₁` in its small-`ε` regime. The prime number theorem in
progressions bounds the two error terms at `D.x₁`, for modulus `q₀` and for
modulus `1`. [Scales and PNT bounds](../src/New/Reduction/OneSidedBound.lean#L86)

[`New.Data.primeRemainder_le`](../src/New/Reduction/OneSidedBound.lean#L45)
uses `New.Data.totalRemainder_eq`, the identity `D.f = #D.aPlaces · φ(q₀)`,
and positivity of `D.m`, `D.a` and `#D.bPlaces` to solve for `R_{q₀}(x)`.
[`New.star_inequality`](../src/New/Reduction/MainInequality.lean#L93)
combines the short-form and spanning bounds (A and B) with the lower bound
for the same covolume plus twice the index (C). Cancellation of the common
main amount yields `D.m * D.totalRemainder ≤ D.f * D.a * D.logB^5`.
The lattice twists in C are regular families of `D.MFoldTwist`, one for each
`PrimePadicIso`. They are built from tame characters for the auxiliary unitary
groups. Their powers control the integrality of the lifts, and the ratios of
twisted and untwisted Hecke values enter the determinant-height bound. The
analytic twists in the zero criterion multiply a Dirichlet character
by a Legendre symbol. [Regular families](../src/New/Determinant/Twist/FitTwists.lean#L234)

[`New.Parameters`](../src/New/Reduction/Data/FieldsAndPlaces.lean#L73)
fixes `q₀` and `d`, and thereby the imaginary quadratic `K = QuadField d`
over `ℚ`. The auxiliary `E` is cyclotomic over this `K` with conductor
`q₁ = q₀ · towerDeg s`. The infinite places are indexed by `Gal(E/K)`
and hence `(ZMod q₁)ˣ`. [`New.Data.aPlaces`](../src/New/Reduction/Data/AdmissibleData.lean#L245)
is the fiber of the identity at level `q₀`. The weight calculation counts
the `bPlaces` correction in that fiber by the congruence `n ≡ 1 mod q₀`.
The Chowla–Selberg constant in the archimedean normalization of `E` is
calibrated to the same weighted prime sum. The estimate branch therefore
needs an arithmetic replacement for the place-count identity and the
period and remainder calibration to feed an arbitrary-base criterion.
[Prime sum extraction](../src/New/Reduction/PrimeSums.lean#L95)

## Reusable interfaces

The exact source signatures below use the notation of their defining files.

[`New.exists_entireL_quadTwist_ne_zero`](../src/Lib/Analytic/QuadraticTwist.lean#L795)
is the specialized choice theorem needed before the general analytic step.

```lean
{N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (quadTwist ξ d) s ≠ 0
```

[`New.IsPolar.landau`](../src/Lib/Analytic/Landau.lean#L229)

```lean
{E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {A β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ A * Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0
```

[`New.eventuallyEq_of_eq_far_right`](../src/Lib/Analytic/Landau.lean#L155)

```lean
{f g : ℂ → ℂ} {a b : ℝ} (hf : MeromorphicOn f {z : ℂ | a < z.re})
    (hg : MeromorphicOn g {z : ℂ | a < z.re})
    (hfg : ∀ z : ℂ, b < z.re → f z = g z) {ρ : ℂ} (hρ : a < ρ.re) :
    f =ᶠ[𝓝[≠] ρ] g
```

[`New.TwistedLattice.covolumeLe_of_normSqAt_le`](../src/New/Reduction/Lattices/TwistedLattice.lean#L313)

```lean
{V T : Type} [AddCommGroup V] [Module ℂ V] [One T] {L : TwistedLattice V T}
    {n : ℕ} {z : Fin n → V} {h : ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ Real.exp h) :
    L.CovolumeLe z (n * h)
```

[`New.star_inequality`](../src/New/Reduction/MainInequality.lean#L93)

```lean
{P : Parameters} (D : Data P) : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
```

The last interface can be used directly for the existing `Data P`. Its
field-independent comparison method also uses the abstract
[`New.TwistedLattice.covolume_add_index_nonneg`](../src/New/Reduction/Lattices/TwistedLattice.lean#L492).
That theorem requires a full independent family, nonzero selected volumes,
integrality at both conjugate places, and bounds for the complementary
vectors and determinant heights. Its lattice model uses rational Gram data
and indexes the p-adic choices by rational primes.
