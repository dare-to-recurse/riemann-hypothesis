# AGENTS.md — Extended Riemann Hypothesis research

All commands involving any compilation or verification must be run inside a systemd-run scope with a 32GiB memory limit and 0 byte swap limit.

No more than three such commands may ever be running concurrently.

All feature branches must be pushed to origin, rebase-merged into the devel branch via a pull request which also closes any corresponding issues.

All commits must be clean of compilation errors, warnings, notes, or hints emitted by the lean compiler, other than diagnostics about the sorry axiom during proof development.

The proof must ultimately be clear of any use of the sorry axiom however.

You are encouraged to break down existing github issues into suitable subtasks assigned to the same milestone if a single issue is too large of a scope for a single feature branch.

## Purpose and scope

This is a research fork of `leanprover-community/riemann-hypothesis`. Its primary
goal is to extend the existing RH and Dirichlet GRH methods to the Extended
Riemann Hypothesis (ERH) for Dedekind zeta functions of arbitrary number fields.

Reuse established formalized mathematics wherever possible. Spend research
effort on the missing argument, the necessary generalizations, and the bridges
between existing libraries. Preserve the upstream RH and Dirichlet GRH results.

ERH research and its supporting infrastructure are in scope here, including
where inherited upstream documentation describes a cleanup-only project. Do
not redirect assigned ERH work to unrelated library roadmaps. Broader Hecke or
automorphic RH work is appropriate when it advances ERH or the owner requests it.

Make concrete progress autonomously within the assigned task. A useful outcome
may be a proved theorem, a verified reduction, a reusable lemma, or a precisely
documented obstruction. An attempted generalization is not guaranteed to succeed.

## Read the checkout first

- Read `README.md`, `GUIDE.md`, applicable nested instructions, and the relevant
  parts of `INDEX.md`, `CONTENTS.md`, and `REFERENCES.md`.
- Inspect `lean-toolchain`, the Lake configuration and manifest, `CACHE.md`,
  `comparator.json`, and relevant CI scripts before changing dependencies or
  verification. The checked-out files determine commands and versions.
- For the existing argument, begin with `src/Statements.lean`, `src/Main.lean`,
  and the reductions under `src/New/Reduction/`, particularly `MainInequality`,
  `OneSidedBound`, and `Zeros`. Follow actual imports and declarations.
- Before substantial work, record the starting revision and relevant baseline
  build status. Preserve unrelated local changes and other workers' edits.

## Changes we want

- Using a result from Mathlib or Tau Ceti in place of our own proof of it, and deleting ours.
- Deleting declarations that nothing uses.
- Proving once, as a lemma, an argument that appears several times.
- Splitting a long proof into lemmas with names and docstrings.
- A more general lemma in place of an old one, if its proof is about as easy. Move the callers to
  it and delete the old one.
- Fixing linter warnings, wrong docstrings and open issues.

## Changes we don't want

- Inlining a lemma into its only caller, or folding helper lemmas into one long proof. A lemma
  used once still tells the reader what that step proves.
- Cutting an `iff` down to one direction, or dropping conclusions from a lemma, because no caller
  needs them.
- Replacing `simp` with a long `simp only [...]` list, or expanding a tactic into many
  hand-written steps, to save a second or a few lines.
- Adding or changing a reference to the literature without checking it against the source. Say
  which edition you checked and give the theorem number.

## Specify the mathematics independently

Here ERH means: for every number field `K` and every complex number `s`,

> If `0 < Re(s) < 1` and `ζ_K(s) = 0`, then `Re(s) = 1/2`.

- Use the established analytic continuation of the Dedekind zeta function.
  Search the pinned libraries for its definition and supporting API first.
  Do not substitute a raw Dirichlet-series `tsum` outside its proved domain of
  convergence. If the continuation is missing, its construction is a real task.
- Keep the target in a small specification module importing only the required
  definitions and foundational results, independently of the proposed proof.
- Prove the connection to this target when using a completed zeta function,
  a different normalization, or a zero-free-half-plane formulation. Account
  explicitly for poles, trivial zeros, and functional-equation hypotheses.
- Inspect full types, quantifiers, implicit arguments, instances, and definitions.
  A familiar name or docstring does not establish mathematical meaning.
- Review the specification separately from proof development. Correct a faulty
  statement explicitly; never weaken the target or change its meaning to repair
  a failing proof. Preserve the existing upstream theorem statements.
- Existence of auxiliary data is part of the proof. Discharge it for every field
  and parameter range used; check nonemptiness, nondegeneracy, and denominators.
  State dependence on `K`, epsilon, degree, and discriminant where relevant.
  Do not demand uniformity beyond what the chosen reduction actually needs.

## Reuse before implementing

Prefer canonical Mathlib definitions and results, then suitable TauCeti results.
Reuse the existing GRH development and relevant Lean Pool projects as well.
This is a preference for compatible established mathematics, not a requirement
to force every library into a single dependency hierarchy.

Before writing a substantial definition or proof:

1. Search the pinned source trees using `rg`, likely namespaces, alternative
   mathematical terminology, and relevant imports. Inspect candidates with
   `#check` and `#print`; compare their actual hypotheses and conclusions.
2. Consult documentation or declaration search when available. Verify any
   promising result against source at a known revision; online documentation
   may describe a newer API than the checkout contains.
3. Import an applicable result directly. Prefer a small conversion, compatibility,
   or generalization lemma over recreating an existing theory.
4. If no suitable result exists, record the material gap and implement only the
   infrastructure the argument needs. Keep searches bounded and purposeful.

- Avoid parallel definitions of number fields, ideals, characters, zeta functions,
  and other standard objects. A useful alternative representation must have
  proved compatibility with the canonical one.
- Do not copy dependency proofs merely to change their namespace. Import the
  smallest practical modules. Do not import or build all of Lean Pool to obtain
  one result; inspect the relevant project's dependency closure first.
- Distinguish established mathematics missing from the libraries, integration
  problems, and mathematical claims for which no proof is known to the project.
  A failed library search does not establish mathematical novelty.
- Separate general-purpose additions from ERH-specific constructions so they can
  later be proposed to the appropriate library. Preserve licenses and provenance.

Useful starting points:

- Mathlib: <https://github.com/leanprover-community/mathlib4>
- TauCeti: <https://github.com/TauCetiProject/TauCeti>
- Lean Pool: <https://github.com/LeanPool/lean-pool>
- Upstream proof: <https://github.com/leanprover-community/riemann-hypothesis>

## Keep dependencies reproducible

- Retain the pinned Lean toolchain and dependency revisions unless an identified
  need justifies a coordinated change. Do not run a broad dependency update to
  fix an isolated elaboration error.
- Check Lean, Mathlib, TauCeti, and any added project's compatibility together.
  Record exact revisions and why an update or additional dependency is needed.
- Prefer an adapter to an unnecessary migration. If importing existing code is
  impractical, document the compatibility or licensing reason and the smallest
  reproducible alternative; copying is not the default.
- Do not rely on unrecorded edits under `.lake/packages`. Dependency changes must
  be represented by pinned source revisions or explicit reproducible patches.
- Use the documented caches without treating cached compilation as independent
  verification. Coordinate updates to pins, caches, and shared build settings.

## Organize proof and research work

Use a distinct `ERH` namespace and keep the upstream entry points working.
Unless the fork already has an equivalent arrangement, use:

- `src/ERH/Statements.lean` for the independently reviewable target.
- `src/ERH/Main.lean` for completed public results.
- Other modules under `src/ERH/` for proved lemmas and explicit reductions.
- `research/` for exploratory files, strategy notes, gaps, and failed approaches.

Register new proof modules with appropriate Lake targets and verification checks.
Do not assume the existing `Lib`, `New`, and `Main` targets discover `src/ERH/`.
Create structure when needed; do not generate empty scaffolding for an entire
speculative proof. Preserve the upstream separation of background theory from
the argument, including the rule that `src/Lib` does not import `src/New`.

Trace the existing proof backwards from its conclusion. Identify which inputs
are general analytic facts and which use Dirichlet characters, cyclotomic fields,
or special arithmetic constructions. Write the exact generalized statements
needed before assigning large implementation tasks.

Choose intermediate cases that test a specific obstruction. Prove every claimed
reduction, including reductions to Galois fields or special families. Do not
assume that changing the field parameter generalizes an arithmetic estimate.
For difficult steps, write a concise mathematical argument before a long Lean
implementation, and seek an independent review of its assumptions.

## Handle unfinished mathematics honestly

- Completed proof modules must contain complete proofs. Track experimental gaps
  under `research/`; `sorry` and `admit` there are placeholders, never evidence.
  No admitted declaration may enter a completed theorem's transitive dependencies.
- Preserve intentional upstream specification machinery such as `Challenge.lean`.
  Its placeholders are not proof dependencies and are not a reason to alter the
  comparison workflow or exempt accepted proofs from checking.
- Prefer conditional theorems with explicit, named hypotheses for intermediate
  reductions. A proved implication from an unproved estimate remains a reduction.
- Audit structure fields, typeclass assumptions, and section variables for hidden
  mathematical obligations. A clean axiom list does not discharge hypotheses.
- Keep a short gap record: exact statement, why it is needed, existing results
  considered, current status, and the next useful attempt. Distinguish an absent
  formalization from a proposed new result, and mark uncertainty honestly.
- If a strategy fails, preserve useful checked lemmas and explain the obstruction.
  Do not repeatedly try superficial tactic changes against a mathematical gap.

## Verification and trust

- Accepted mathematical results may depend only on the foundational axioms
  permitted by the project: `propext`, `Quot.sound`, and `Classical.choice`.
  Do not add `sorryAx`, new mathematical axioms, or a larger trust allowance.
- Use proof-producing tactics and computations whose proofs satisfy this policy.
  Do not use `native_decide` or other compiler-trusted shortcuts when they add
  dependencies outside the permitted axioms. Ordinary checked automation is fine.
- Inspect both `#print axioms` and the full type of each claimed public result.
  Check the transitive dependencies, not just the text of the final file.

## Build efficiently and preserve readability

- Follow `CACHE.md` for setup; the upstream cache entry point is
  `lake exe cache get`. Use the pinned environment for every Lean invocation.
- During iteration, build the affected module targets first. Check relevant
  consumers after interface changes. Use `lake build` for integration at meaningful
  checkpoints, and ensure it includes the new ERH targets.
- Run the required checks against the final revision before declaring a task
  complete. Broaden checking for changes to dependencies, imports, global settings,
  or shared definitions; avoid repeated full rebuilds without a concrete reason.
- Keep proofs readable: meaningful helper lemmas, accurate docstrings, and small
  imports. Preserve useful theorem generality and conclusions when refactoring.
  Avoid unrelated cleanup and global automation changes.
- Verify literature references against the original source. Record the theorem
  or section and version, and explain differences in assumptions or normalization.
- Separate a build limitation from a mathematical failure. Report what ran, what
  passed, and what remains unchecked without claiming success from an attempted run.

## Commit progress regularly

- Group related changes into multiple commits on a `feature/...` branch,
  which you must then merge into the `devel` branch once completed,
  before moving on to the next implementation step.
- Merges must not be squashed, commit history must always be preserved.
- Make regular local Git commits throughout the work. Commit after each coherent
  increment: a proved lemma or small related group, an API bridge, a verified
  reduction, a dependency change, or a useful research checkpoint. Do not wait
  until the whole task or ERH proof is finished.
- Save recoverable progress before a handoff, session end, substantial refactor,
  or change of mathematical approach. For a long unresolved step, checkpoint the
  useful code and current reasoning instead of accumulating a large uncommitted
  diff. There is no requirement to commit every tactic edit or follow a timer.
- Check `git status`, inspect the diff, stage explicit task-owned paths, and
  inspect `git diff --cached` before committing. Exclude unrelated edits, secrets,
  caches, generated build files, and disposable logs.
- Use focused commits and meaningful messages describing the mathematical or
  integration change. Preserve useful failed-approach notes. Do not bypass commit
  hooks merely to hide a failure; retain a documented local checkpoint if a hook
  prevents committing unfinished work.
- Commits, pushes to `feature/...` branches, and merges into the `devel` branch
  are part of the normal workflow and need no repeated confirmation by the user.

## Parallel work and handoff

- Delegate independent tasks with explicit statements, owned files, dependencies,
  and completion criteria. Coordinate shared definitions before implementation.
- Use separate worktrees or checkouts, each with its own branch, for concurrent
  edits. Coordinate changes to shared files, manifests, and verification settings.
- Limit concurrent expensive builds to available RAM, disk space, and I/O.
  Reuse supported immutable caches; do not share mutable build state unsafely.
- Keep changes focused and integration checkpoints small. Prepare reusable work
  for upstream contribution, but publish, push, or contact maintainers only when
  authorized by the owner. Follow the destination project's contribution rules.
- End each task with the result and declaration names, branch and latest commit
  hash, checks actually completed, remaining obligations, any uncommitted changes,
  and the next useful step. Keep detailed logs out of the summary unless they
  explain a failure or a performance issue.

Progress is measured by verified mathematics and clarified obstacles. Never
describe scaffolding, a conditional reduction, or a special case as a proof of ERH.
