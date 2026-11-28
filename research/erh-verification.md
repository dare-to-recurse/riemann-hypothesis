# ERH verification

The `ERH` Lake library is included in `lake build`. It contains the independent
specifications, the continuation comparisons, and the proofs for `ℚ` and
its finite abelian extensions.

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
reference spells out the pointwise propositions and uses the independent
Formal Conjectures formulation for the public abelian result. It imports the
inherited `Challenge` for the five upstream
statements, whose standalone configuration is still `comparator.json`.
The new configuration requests statement comparison, an axiom check, Lean
kernel replay, and nanoda replay for the solution export. It uses the pinned
toolchain's bundled `nanoda_bin` and requires an environment where Comparator
can create its `bwrap` sandbox.

The rational theorem uses the pinned identity between the continued Dedekind
zeta of `ℚ` and `riemannZeta` away from `1`. The lower strip inequality
excludes the negative even integers and the upper inequality excludes `1`,
so `riemannZeta_eq_zero_re` applies. This is a control for the verification
path using an inherited proof. The pointwise target for general number fields
is spelled out in [`ERH.Statements`](../src/ERH/Statements.lean).

On revision `49ef49074`, the default Lake build and both axiom printouts
passed. Comparator matched all six statements and passed its axiom gate.
Both nanoda and Lean's default kernel accepted the six-theorem solution
export. Comparator exited successfully.

The Milestone 02 configuration also compares the cyclotomic, quadratic,
cyclotomic-subfield, and abelian theorems. On `ad2707cb3`, Comparator matched
all eleven statements and passed the axiom gate. Nanoda accepted the export.
Lean's default-kernel replay was still running at the integration checkpoint.

To check the worked examples after `lake build`, run the following commands.

```sh
lake env lean research/ERHFoundationChecks.lean
lake env lean research/ERHCyclotomicChecks.lean
lake env lean research/ERHQuadraticChecks.lean
lake env lean research/ERHCyclotomicSubfieldChecks.lean
lake env lean research/ERHAbelianChecks.lean
```

A separate [Comparator configuration](../comparator-erh-hecke.json) checks
the relative abelian product on the half-plane of absolute convergence,
its conditional continuation and zero transfer, and the conditional
finite-order Hecke equivalence. The reference is
[`ERHHeckeChallenge.lean`](../ERHHeckeChallenge.lean).

On `2c43011b3`, the Lake build and 74-declaration axiom audit passed.
Comparator matched all four statements and passed the axiom gate. Nanoda
accepted the export. Lean's default-kernel replay was still running at
the integration checkpoint.

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator-erh-hecke.json
lake env lean research/ERHFiniteOrderHeckeChecks.lean
lake env lean research/ERHCyclicClassFieldChecks.lean
lake env lean research/ERHAbelianFactorizationChecks.lean
lake env lean research/ERHHeckeEquivalenceChecks.lean
```

## Negative control

In a temporary directory, a candidate with the same explicit theorem type
and an admitted proof was built and exported with the pinned `leanexport`.
Comparator was given the reference and candidate exports through
`--challenge-from-export` and `--solution-from-export`, using only the
rational theorem as the target and the same permitted axioms. It matched
the statement and exited with status 1 at the axiom check with
`Illegal axiom detected: 'sorryAx'`.
