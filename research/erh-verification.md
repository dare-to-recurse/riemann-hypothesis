# ERH verification

The `ERH` Lake library is included in `lake build`. It contains the independent
Formal Conjectures specification, the continuation comparisons, and the
theorems for the rational field and all finite abelian extensions of it.

Run local Lean verification from the repository root in a systemd user scope
with a 32 GiB memory limit and swap disabled. Run at most three commands at
once and use separate build trees for concurrent commands that compile files.
Use the pinned toolchain and the documented [cache setup](../CACHE.md).

```sh
lean_limited() {
  systemd-run --user --scope --quiet -p MemoryMax=32G -p MemorySwapMax=0 -- "$@"
}

lean_limited lake build
lean_limited lake env lean scripts/PrintAxioms.lean
lean_limited lake env lean scripts/PrintERHAxioms.lean
```

The extended Comparator configuration is available for optional independent
verification.

```sh
lean_limited bash -euc '
  export PATH="$(lean --print-prefix)/bin:$PATH"
  lake comparator --config comparator-erh.json
'
```

The comparator configuration builds [`ERHChallenge.lean`](../ERHChallenge.lean)
as the reference and [`ERH.Main`](../src/ERH/Main.lean) as the solution. The
reference records both the Formal Conjectures formulation and the pointwise
theorems for the rational, cyclotomic, quadratic, cyclotomic subfield, and
abelian cases. It imports the inherited `Challenge` for the five upstream
statements, whose standalone configuration is `comparator.json`.
The new configuration requests statement comparison, an axiom check, Lean
kernel replay, and nanoda replay for the solution export. It uses the pinned
toolchain's bundled `nanoda_bin` and requires an environment where Comparator
can create its `bwrap` sandbox.

The default build is clean at `c2021da21`. Building the separate reference target
emits the expected `sorry` warnings in `Challenge.lean` and `ERHChallenge.lean`.
The proof axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`.

For Milestone 02 at `a1ca739ea`, the default build, statement comparison,
axiom gate, and nanoda passed. The subsequent whole-export Lean replay reached
its scope’s memory limit. The default compiler and the axiom audit provide the
required verification under the current workflow.

The pointwise rational theorem uses the pinned identity between the continued
Dedekind zeta of `ℚ` and `riemannZeta` away from `1`. The lower strip inequality
excludes the negative even integers and the upper inequality excludes `1`,
so `riemannZeta_eq_zero_re` applies. The existence and uniqueness bridge in
[`ERH.Specification`](../src/ERH/Specification.lean) then gives the rational
instance of the adopted target from [`ERH.Statements`](../src/ERH/Statements.lean).

After building `ERH.Main`, check the abelian theorem on the trivial extension
and the proper cubic real subfield of `ℚ(ζ₇)` with
`lean_limited lake env lean research/ERHAbelianChecks.lean`.

The primitive continuation and relative abelian zeta product also have a
separate reference and Comparator configuration. The default build excludes
the reference's expected `sorry` diagnostics.
[Reference](../ERHArtinChallenge.lean) · [Configuration](../comparator-erh-artin.json)

```sh
lean_limited lake env lean research/ERHAbelianFactorizationChecks.lean
lean_limited bash -euc '
  export PATH="$(lean --print-prefix)/bin:$PATH"
  lake comparator --config comparator-erh-artin.json
'
```

The universal equivalence and its pointwise Hecke normalization have an
independent reference in the same format.
[Reference](../ERHHeckeEquivalenceChallenge.lean) · [Configuration](../comparator-erh-equivalence.json)

```sh
lean_limited lake env lean research/ERHHeckeEquivalenceChecks.lean
lean_limited bash -euc '
  export PATH="$(lean --print-prefix)/bin:$PATH"
  lake comparator --config comparator-erh-equivalence.json
'
```

## Negative control

In a temporary directory, a candidate for `ERH.extendedRiemannHypothesis_rat`
with the same explicit theorem type and an admitted proof was built and exported
with the pinned `leanexport`.
Comparator was given the reference and candidate exports through
`--challenge-from-export` and `--solution-from-export`, using only the
rational theorem as the target and the same permitted axioms. It matched
the statement and exited with status 1 at the axiom check with
`Illegal axiom detected: 'sorryAx'`.
