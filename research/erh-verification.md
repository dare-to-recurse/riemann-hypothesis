# ERH verification

The `ERH` Lake library is included in `lake build`. It contains the independent
Formal Conjectures specification, the continuation comparisons, and the
rational-field controls `ERH.extendedRiemannHypothesis_rat` and
`ERH.dedekindZetaZerosOnLine_rat`.

From the repository root, use the pinned toolchain and the cache setup in
[`CACHE.md`](../CACHE.md):

```sh
lake build
lake env lean scripts/PrintAxioms.lean
lake env lean scripts/PrintERHAxioms.lean
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator-erh.json
```

The comparator configuration builds [`ERHChallenge.lean`](../ERHChallenge.lean)
as the reference and [`ERH.Main`](../src/ERH/Main.lean) as the solution. The
reference spells out the rational instances of the Formal Conjectures target
and its pointwise specialization. It imports the inherited `Challenge` for the
five upstream statements, whose standalone configuration is `comparator.json`.
The new configuration requests statement comparison, an axiom check, Lean
kernel replay, and nanoda replay for the solution export. It uses the pinned
toolchain's bundled `nanoda_bin` and requires an environment where Comparator
can create its `bwrap` sandbox.

The pointwise rational theorem uses the pinned identity between the continued
Dedekind zeta of `ℚ` and `riemannZeta` away from `1`. The lower strip inequality
excludes the negative even integers and the upper inequality excludes `1`,
so `riemannZeta_eq_zero_re` applies. The existence and uniqueness bridge in
[`ERH.Specification`](../src/ERH/Specification.lean) then gives the rational
instance of the adopted target from [`ERH.Statements`](../src/ERH/Statements.lean).

## Negative control

In a temporary directory, a candidate for `ERH.extendedRiemannHypothesis_rat`
with the same explicit theorem type and an admitted proof was built and exported
with the pinned `leanexport`.
Comparator was given the reference and candidate exports through
`--challenge-from-export` and `--solution-from-export`, using only the
rational theorem as the target and the same permitted axioms. It matched
the statement and exited with status 1 at the axiom check with
`Illegal axiom detected: 'sorryAx'`.
