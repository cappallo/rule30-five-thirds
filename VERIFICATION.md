# Checking Corollary 11.3

## Additive extension, 18 December 2026

A local Lean 4.35.0 build of `FiveThirds` with the existing dependency checkouts passed. The three [additional theorems](ADDITIVE.md) and all three original root-module headlines reported exactly `[propext, Classical.choice, Quot.sound]`. The [source checksums](SHA256SUMS) apply to this revision. The archived log and the Palomar statement concern the original result.

## Original verification

The following report describes [v1.0.0](https://github.com/cappallo/rule30-five-thirds/releases/tag/v1.0.0). The Palomar submission keeps all 44 Lean files in that proof unchanged and adds a separate, statement-only Challenge module. Its one intentional placeholder is outside the proof's import graph. The current SHA256SUMS includes the challenge and comparator configuration.

The 43 proof modules and the separate [short audit statement](Audit.lean) passed Lean 4.35.0 on 16 December 2026. Together they contain 29,544 lines including comments and generated arithmetic cases. The formal statement uses Mathlib's `Filter.limsup` in the extended nonnegative reals.

## How to check

Run the [rebuild commands](README.md#rebuild) or consult the [GitHub Actions runs](https://github.com/cappallo/rule30-five-thirds/actions/workflows/check.yml). The local [build log](build.log) records a fresh Lake build under Windows with the pinned Lean version and existing local checkouts of the dependencies. The file [SHA256SUMS](SHA256SUMS) lists the sources and build configuration. In the local commands `lake --packages=<local dependency paths> build FiveThirds` and `lake --packages=<local dependency paths> env lean Audit.lean`, the override provided external dependencies only. The public workflow uses the committed manifest.

## Axiom report

```text
'Five.delayed_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Five.rule30_five_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Five.singleton_center' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rule30Audit.corollary_11_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are propositional extensionality, classical choice and quotient soundness. No custom mathematical axiom, admitted result or native-evaluation axiom occurs in these dependency lists. The moving-edge calculation uses kernel reduction. The finite exclusions are checked by Lean. A solver helped select arithmetic cases during development. The proof does not depend on the solver's correctness.

The audit theorem spells out the cellular automaton, factor complexity, two observations and finite-window decoding. It identifies an arbitrary diagram satisfying the update equation with the evolution used by the main proof. This is a second statement of the result, proved from the same formalization. Computational checking does not establish priority or peer review.
