# The Rule 30 lower bound of 5/3 in Lean

[![Verify Corollary 11.3](https://github.com/cappallo/rule30-five-thirds/actions/workflows/check.yml/badge.svg)](https://github.com/cappallo/rule30-five-thirds/actions/workflows/check.yml)

This package proves Corollary 11.3 of Trevor Cappallo’s [*First repetitions and two sharp thresholds for factor complexity*](https://hexagonmath.org/pdf/2612.01802v1). The entry point is [FiveThirds.lean](FiveThirds.lean), theorem `Five.rule30_five_thirds`. The namespace is `Five`.

**[Read the short statement in Audit.lean](Audit.lean)** · [Full theorem](FiveThirds.lean) · [Verification report](VERIFICATION.md)

The short file states the result directly for any space-time diagram obeying Rule 30. It defines both observations, the factor count, the limsup, and the decoder using Mathlib. Its proof identifies that diagram with the evolution used by the full proof. Lean checks this connection.

## Statement

Let the initial row on the integers have a leftmost black cell. At any fixed site $i$, write $L(t)=X_i(t)$ and $R(t)=X_{i+1}(t)$. For a one-sided word $x$, $p_x(n)$ counts the distinct contiguous blocks of length $n$ at all nonnegative starts, allowing overlaps. Define

$$
\rho(x)=\limsup_{n\to\infty}\frac{p_x(n)}n.
$$

The theorem gives $\rho(x)\ge 5/3$ for each of the following words.

* The three-valued observation $(L(t), L(t)\lor R(t))$.
* The adjacent pair $(L(t),R(t))$.
* Any infinite word over a finite alphabet that decodes to any tail of the first observation. A fixed-width window moves one place at a time. Each window produces a fixed finite string, possibly empty. Concatenating these strings must give the entire infinite tail.

The hypothesis on the right side of the seed is unrestricted. `Five.singleton_center` specializes the two observations to a single black cell at the origin and $i=0$. Both observations still use the neighboring site. This gives no lower bound of 5/3 for the single center column in isolation. The result is a lower bound on a limsup. It gives neither equality nor a pointwise bound of $5n/3$ for every large $n$.

### [Unbounded excess above five thirds](ADDITIVE.md)

For both Rule 30 observations the graph of $p(n)$ rises arbitrarily far above the line $5n/3$. At every site and for any $B,N$, there exists $n\ge N$ with $3p(n)>5n+B$. See `Five.rule30_excess`, `Five.singleton_excess`, and the general result for words with delayed repetitions, `Five.delayed_excess`. The original slope bound for variable-length decoding remains in force.

### [A stronger logarithmic bound for the two Rule 30 observations](WIDE_REPEATS.md)

At every fixed site of every row with a leftmost black cell, at arbitrarily large lengths,

$$
  3p(n)-5n\ge 102\bigl(\log_2 n+\log_2\log_2 n\bigr)-O(1).
$$

This paper proof uses [the earlier logarithmic transfer](LOGARITHMIC.md) and a [finite moving-edge check](supplement/WIDE_EDGE.md). The improvement comes from comparing widely separated copies of the same transition between periodic stretches. [Scale.lean](FiveThirds/Scale.lean) proves the earlier return-distance lemmas and a ratio bound. The full quantitative theorem remains outside Lean.

## Rebuild

Use Lean 4.35.0, selected by [lean-toolchain](lean-toolchain). [lakefile.toml](lakefile.toml) pins Mathlib to commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. [lake-manifest.json](lake-manifest.json) pins its dependencies. From the unpacked directory, with Elan and Git installed, run

```sh
lake exe cache get
lake build FiveThirds
lake env lean Audit.lean
```

The first command obtains compiled Mathlib dependencies. No Rule30PrizeKit checkout, external solver, Python script, or manuscript file is needed. The arithmetic case proofs are included in the source. The build of the root module prints the axiom dependencies of all six headline results. See [VERIFICATION.md](VERIFICATION.md) for the local build record.

## Palomar statement and proof

[Challenge.lean](Challenge.lean) states Corollary 11.3 using Mathlib alone. Its single deliberate `sorry` marks the blank proof slot for Comparator. [Audit.lean](Audit.lean) is the separate solution module. It imports the full proof and supplies the same definitions and theorem with no gaps. The proof never imports the challenge. [comparator.json](comparator.json) asks Comparator to match the complete theorem, including the decoder clause.

Run `lake build Challenge Audit` to build both modules. The warning in Challenge is expected. Building both files alone does not perform the comparison. The Palomar preflight workflow runs the comparison separately.

The Palomar submission used the proof from [v1.0.0](https://github.com/cappallo/rule30-five-thirds/releases/tag/v1.0.0). [formalization.yaml](formalization.yaml) records its scope, sources, automation and review status. The repository is licensed under [CC BY 4.0](LICENSE). Cited works and external dependencies retain their own licenses.

## Reading the proof

| File | Role |
| --- | --- |
| [Observation](FiveThirds/Observation.lean) | Defines the Rule 30 evolution on the full integer line. Verifies the moving-edge marker, westward reconstruction, extraction of a limiting prehistory and the obstruction to periodic tails. Proves `maskDelay` and `pairDelay`. |
| [Factors](FiveThirds/Factors.lean) | Defines ordinary and recurrent factor counts, first differences, and right-special blocks. `FiveThirds` tests every rational slope strictly below $5/3$. |
| [Position](FiveThirds/Position.lean) and [Returns](FiveThirds/Returns.lean) | Convert the delay into strict inequalities and construct the initial pair of returns with a possibly partial first gap. |
| [Counting](FiveThirds/Counting.lean) | Counts discarded initial blocks and recurrent branches separately. Establishes a finite maximum for the relevant recurring run lengths. |
| [Regroup](FiveThirds/Regroup.lean) | Proves the transition for one recurring positive run length, including the two changes of cutoff. |
| [Branches](FiveThirds/Branches.lean) and [Coupling](FiveThirds/Coupling.lean) | Exclude two recurring positive run lengths by counting extra branches and regrouping the two possible pairings. |
| [Transitions](FiveThirds/Transitions.lean), [Cuts](FiveThirds/Cuts.lean) and [Sequence](FiveThirds/Sequence.lean) | Map the word construction to integer constraints for each of seven transitions. |
| [Elimination](FiveThirds/Elimination.lean) | Uses the finite case proofs in `Cutone*`, `Cuttwo*`, `Cutthree0`, `ProofThree`, and `Pieces/` to exclude an infinite sequence satisfying the extra margins. |
| [Infinite](FiveThirds/Infinite.lean) | Derives `delayed_excess` and `delayed_fiveThirds`. Applies both to the two observations. |
| [Weights](FiveThirds/Weights.lean), [Decoding](FiveThirds/Decoding.lean) | Establish the needed transfer through finite-window decoders with erasures. |
| [Slope](FiveThirds/Slope.lean) | Converts the rational inequalities into the literal Mathlib `Filter.limsup` bound in the extended nonnegative reals, including infinite upper limits. |

## Relation to the manuscript

The formal proof addresses the lower bound needed in the Rule 30 corollary. It also proves `Five.delayed_lower_bound` for arbitrary finite alphabets. Its hypothesis says that for every $K$, for all sufficiently large $n$, every matching pair of length-$n$ blocks with starts $i<j$ has $j\ge n+K$. This is exactly the diverging additive delay condition in the paper. No recurrence, classification, or low-complexity assumption appears in the Rule 30 theorem.

Two direct arguments shorten the path to this specific conclusion.

1. The [additive extension](ADDITIVE.md) starts at a long marker. Each comparison is long or has a sufficiently late second start. This gives an arbitrarily large fixed saving in the return-word argument. The proof then uses a diverging margin along the infinite sequence of transitions and avoids a separate general classification theorem.
2. For the decoder clause, a unique right-special block at selected lengths forces a common subblock in every sufficiently long window. Iterating this observation gives arbitrarily close upper and lower output counts in windows of one fixed length. An injection accounting for offsets inside output strings transfers the slope bound. This proves the required implication for a delayed output.

The scope excludes the general sharpness constructions, irrationality-exponent results and the full classification of exceptional words.

## Credits

Trevor Cappallo posed the underlying question and directed the investigation. As recorded in the preprint, OpenAI Codex developed the construction, proofs and finite calculations, and drafted the manuscript. Claude identified a spacing issue in an earlier argument. OpenAI Codex produced this formalization, incorporating parts of the earlier Lean supplement. The moving-edge marker is due to bair82 with ChatGPT and Gemini, [Rule30PrizeKit PR 583](https://github.com/WolframInstitute/Rule30PrizeKit/pull/583). [Observation](FiveThirds/Observation.lean) implements the marker calculation from Lemma 11.1 afresh with an unbounded integer orbit. The masked reconstruction for the singleton is credited to T. Lowry and OpenAI Codex, [Rule30PrizeKit PR 379](https://github.com/WolframInstitute/Rule30PrizeKit/pull/379).
