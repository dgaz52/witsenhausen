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

[Challenge.lean](Challenge.lean) states six results using Mathlib alone.
It defines the finite algorithm, including its cutoff rules, table entries,
tie breaking and interpretation of the returned data as real controls.
[Solution.lean](Solution.lean) imports the proof library and supplies the
remaining proofs. [comparator.json](comparator.json) names the six theorems.
The solver itself is a concrete definition in both developments. No function
in the Challenge has an omitted body.

### A finite construction for positive rational parameters

For rational k and σ greater than zero and any integer p ≥ 1,
`Witsenhausen.Numeric.solve k σ p` returns a rational cost, a list of first
states and a finite description of the second controller. It takes no
optimizer, value estimate or accuracy oracle as input.

1. The algorithm truncates and discretizes the Gaussian variables and
   candidate actions. It encloses Gaussian cell masses and decoder losses
   with rational arithmetic and rounds the table entries down.
2. For each rectangle of decoder coefficients, it scores the candidate
   actions in each row and chooses the least index in a tie. The minimum
   table score gives the cost estimate.
3. It scans bit prefixes in order, requiring agreement with the acceptance
   tests at every stage through p. The first passing prefix determines the
   policy rectangle. The resulting policies need not minimize the stage
   table exactly. This selection makes the whole sequence converge.

The two proofs in [ExecutableSolution.lean](Witsenhausen/ExecutableSolution.lean)
are compared directly.

- `Witsenhausen.Numeric.solve_correct` bounds the returned cost error and
  the excess cost of the returned controls by 2⁻ᵖ. It proves the series
  identity and all convergence statements below for these specific outputs.
  It also characterizes minimizing streams by the computed stage tests.
- `Witsenhausen.Numeric.all_solutions` classifies an admissible pair as
  optimal exactly when it agrees almost everywhere with a pair encoded
  by a stream passing all stages. Each test reads a finite prefix.
  The condition over all stages is infinite.

### Evaluating a finite policy

`Witsenhausen.Numeric.evaluate_controls` applies to every returned answer.
For rational σ, x and y, `firstControl` gives the exact first action at x.
Given any natural number d, `evaluationDegree` chooses the truncation order
for `secondControl`. The resulting rational interval contains the second
action at y and has width strictly below 2⁻ᵈ.

Here p controls the expected excess cost and d controls evaluation of the
chosen finite policy. Neither bound gives a pointwise error guarantee
relative to the limiting optimal controller.

### How the algorithm is fixed by the comparison

Splitting the proof into modules changes the internal names Lean generates
for some auxiliary proofs and recursive definitions. For eight functions,
the Comparator configuration therefore compares the signatures and delegates
the check of behavior to the sixth theorem,
`Witsenhausen.Numeric.construction_equations`. It states the following
identities explicitly in both files.

- `bitsToReal` and `linearEnvelope` use the displayed binary series and
  clipping envelope.
- `Stage.rect` uses the specified binary prefix at every coordinate.
- `Numeric.first` and `seriesE` obey their base and successor equations.
- `primitiveE` is the specified finite sum.
- `adaptiveData` fixes every mass, action cost and noise entry.
- `Answer.first` fixes the row lookup, including endpoints and the fallback
  outside the grid.

These equations constrain every input. The remaining definitions used by
the targets, including `solve`, are checked through their dependencies.

### Positive real parameters

The following two statements also apply when the parameters are irrational.

#### Exact cost and attainment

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

This real-parameter theorem quantifies over the sequences. The proof supplies the specific
sequences in [OptimalStrategiesAndCost.lean](Witsenhausen/OptimalStrategiesAndCost.lean).
This existential statement alone does not specify an algorithm.

#### Which pairs are optimal?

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

The results address the value, attainment and policy conclusions of
Theorem 2.1 in the additive control convention. The real-parameter proof
uses classical choice. The rational solver in
[AdaptiveSolver.lean](Witsenhausen/AdaptiveSolver.lean) uses its own
sufficient precision schedules and enumeration order. The evaluation
theorem additionally certifies arithmetic on a finite policy description.

The comparison does not establish a uniform rate of convergence to an
individual optimal policy, a closed form or practical running time.
[BitBudget.lean](Witsenhausen/BitBudget.lean) bounds a defined padded
budget. Proving that every operation of the implementation fits that budget
remains open. No end-to-end runtime guarantee is claimed.

## Additional numerical benchmark

[SharpBenchmark.lean](Witsenhausen/SharpBenchmark.lean) targets the interval
`0.1561947 < controlMinCost (1/25) 5 < 0.16692231010542374877`.
This is a separate numerical enclosure for one choice of parameters.
Its verification is pending until the full workflow succeeds on the commit
being considered.

In GitHub Actions, choose **Verify full benchmark** and **Run workflow**.
The common job compiles shared modules, including the supplementary results.
Each of 41 parallel jobs checks one knot with 18 layers. The final job
imports the compiled modules from that run, checks the combined result
and audits the axioms of the lower bound and interval theorems.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The workflow uses temporary compiled artifacts. Rerun all jobs if they expire.

## Reproduction of the six comparison targets

Use Lean 4.36.0 and the Mathlib commit in [lake-manifest.json](lake-manifest.json).
From the repository root, run the following on Linux with Git, Elan, Python 3
and bubblewrap configured for unprivileged user namespaces.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The six deliberate theorem proof holes in Challenge are expected. No solution proof
may use a proof hole or an axiom beyond propext, Classical.choice and Quot.sound.
On push, **Verify Lean formalization** runs the default build and Comparator
on GitHub Actions. This checks the six targets separately from the benchmark.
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
