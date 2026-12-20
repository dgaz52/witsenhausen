# Optimal strategies and exact costs in Witsenhausen’s counterexample

David Ganz · [Hexagon 2612.02440, version 1](https://hexagonmath.org/2612.02440) · [Apache-2.0](LICENSE)

Let U and V be independent standard Gaussian variables and set X = σU.
The first controller moves X to T = X + u₁(X). The second sees T + V and
moves T to T + u₂(T + V). For positive k and σ, minimize

$$
\mathbb E\left[k u_1(X)^2 + (T + u_2(T+V))^2\right].
$$

The coefficient of squared effort is k. Both controls must be measurable,
with finite expected squared effort and finite expected squared terminal
state. The infimum in the formal statement ranges over all such pairs.

## Results submitted for comparison

[Challenge.lean](Challenge.lean) states two results independently of the
proof library. [Solution.lean](Solution.lean) proves them from the development.
[comparator.json](comparator.json) lists both theorems and all 24 definitions
used to describe the problem and the coded policies.

### Exact cost and attainment

`Witsenhausen.exact_cost_and_attainment` gives rational values vₚ and pairs
of admissible controls for each integer p ≥ 1. Both the absolute error in
vₚ and the excess cost of the pair are at most 2⁻ᵖ. The minimum equals

$$
v_1 + \sum_{p=1}^{\infty}(v_{p+1}-v_p),
$$

and the series converges absolutely. The first controls converge pointwise
outside a countable set. The second converge locally uniformly. Both realized
actions converge in mean square when the same U and V drive every stage.
The limiting pair attains the minimum.

The comparison quantifies over the sequences. The proof supplies the specific
sequences in [OptimalStrategiesAndCost.lean](Witsenhausen/OptimalStrategiesAndCost.lean).
This existential statement alone does not specify an algorithm.

### Which pairs are optimal?

`Witsenhausen.optimal_policy_classification` characterizes **every** admissible
optimal pair. A bit stream encodes coefficients of a power series. Its formal
derivative divided by the series, with a denominator floor and clipping,
defines the decoder. At each input take the least minimizer of the effort
plus the decoder's conditional risk.

A pair is optimal exactly when some stream has integrated conditional minimum
equal to the optimal cost, the first state agrees with this least minimizer
almost surely under the source law, and the second control agrees with the
negative decoder Lebesgue almost everywhere. Neither the stream nor the
optimal pair is asserted to be unique. The proof combines
[AllOptimalControls.lean](Witsenhausen/AllOptimalControls.lean) with
`stageTest_optimal_iff`, which equates the value test with passing every stage.

## Relation to the paper

These two statements isolate the value, attainment and policy conclusions
of Theorem 2.1. The formalization uses the additive control convention.
For real inputs the construction uses classical choice. For positive rational
inputs [AdaptiveSolver.lean](Witsenhausen/AdaptiveSolver.lean) implements a
finite solver. [ExecutableSolution.lean](Witsenhausen/ExecutableSolution.lean)
contains its correctness and classification theorems. Its precision schedules
and enumeration order can differ from the manuscript.

The executable solver and complexity results are **outside the two comparison
targets**. [BitBudget.lean](Witsenhausen/BitBudget.lean) bounds a defined padded
budget. Proving that every operation of the implementation fits that budget
remains open. No end-to-end runtime guarantee is claimed.

## Reproduction

Use Lean 4.36.0 and the Mathlib commit in [lake-manifest.json](lake-manifest.json).
From the repository root, run the following on Linux with Git, Elan, Python 3
and bubblewrap configured for unprivileged user namespaces.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The two deliberate proof holes in Challenge are expected. No solution proof
may use a proof hole or an axiom beyond propext, Classical.choice and Quot.sound.
The verification workflow runs the build and Comparator on GitHub Actions.
Use the output for the exact commit under review. A successful local check
does not imply registration by [Palomar](https://palomar-registry.org/).

## Authorship and review

David Ganz supplied the mathematical source and directed the project.
Claude, Codex and Gemini contributed Lean code. Codex prepared this module
edition and its comparison files. No human reviewed the formal statements
or proofs for accuracy. [formalization.yaml](formalization.yaml) records
the scope, automation and review status.

The verification scripts and workflow are adapted from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate)
under Apache-2.0.
