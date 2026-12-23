# Optimal strategies and exact costs in Witsenhausen’s counterexample

David Ganz · [Hexagon 2612.02440, version 1](https://hexagonmath.org/2612.02440) · [Apache-2.0](LICENSE)

This repository formalizes a constructive solution of the scalar Gaussian
problem in Lean 4. For positive rational parameters, a single finite solver
returns a cost estimate and two policies. At precision p ≥ 1, the cost
estimate is within 2⁻ᵖ of the global minimum and the policies cost at most
2⁻ᵖ above it. As p increases, the entire sequence of realized actions
converges in mean square to an optimal pair, even if several pairs minimize
the cost.

The exact value is specified by a convergent series. The error bound controls
cost. It gives no stopping rule for how close the policies are to their limit.

The seventh comparison target gives the classical benchmark at effort
coefficient 1/25 and source standard deviation 5. The exact minimum satisfies

`0.15619554276 < controlMinCost (1/25) 5 < 0.16692231010363374877`.

## Contribution and priority

Earlier work already gives constructive solutions and Lean proofs of global
optimality. We claim neither the first constructive solution nor the first
Lean formalization of the problem.

**In Lean**, the distinguishing feature is what the solver takes as input.
Given only rational k, σ and a natural number p, it generates the search
space, builds the numerical tables, selects a policy and returns a rational
cost. The error and convergence theorems apply to those very outputs.
No complete candidate list has to be supplied. We found no earlier public
Lean implementation combining all these features in our literature search
through December 20, 2026. We make no claim about who first completed a
verified build.

**In the paper**, [Theorem 3.1 and §3.5](https://hexagonmath.org/pdf/2612.02440v1#page=17)
give a stronger running-time result. For fixed positive rational parameters,
the same construction achieves the two cost guarantees and selects one
converging sequence of policy pairs in $2^{O_{k,\sigma}(p\log(p+2))}$
bit operations per precision level. We found no earlier statement combining
that time bound with convergence of both realized actions to one optimizer
without a uniqueness assumption. Li's earlier manuscript already gives
the time bound for computing a value enclosure and a near-optimal pair.
The faster algorithm and its runtime proof are outside the Lean comparison.

See [Prior and related work](#prior-and-related-work) for the comparisons
behind these qualified observations.

## Problem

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

[Challenge.lean](Challenge.lean) states seven results using Mathlib alone.
It defines the finite algorithm, including its cutoff rules, table entries,
tie breaking and interpretation of the returned data as real controls.
[Solution.lean](Solution.lean) imports the proof library and supplies the
remaining constructive proofs. [BenchmarkSolution.lean](BenchmarkSolution.lean)
imports both Solution and the numerical certificate. [comparator.json](comparator.json)
selects the seven theorems.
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

## Certified numerical benchmark

At [revision 60eb0222](https://github.com/dgaz52/witsenhausen/blob/60eb0222cbd3e7b4060e82d9401a6507988034ff/Witsenhausen/SharpBenchmark.lean), Lean verified the interval
`0.1561947 < controlMinCost (1/25) 5 < 0.16692231010542374877`.
This is a separate numerical enclosure for one choice of parameters.
The [successful benchmark run](https://github.com/dgaz52/witsenhausen/actions/runs/50594887570)
checked both endpoints. The upper bound improves the one stated in
[Theorem 10.1](https://hexagonmath.org/pdf/2612.02440v1#page=59).

The seventh target, [Witsenhausen.sharp_benchmark](Witsenhausen/SharpBenchmark.lean),
tightens both endpoints to the interval above. The [corrected certificate
run](https://github.com/dgaz52/witsenhausen/actions/runs/50685290606) checked
the final proof and its axioms at revision `12732d71`, reusing compiled
dependencies from the preceding run after checking their sources. This
interval implies the earlier one. The seventh target uses the same
`controlMinCost` as the general solver. Separate arithmetic estimates
below have additional hypotheses and do not enter this theorem.

In GitHub Actions, choose **Verify full benchmark** and **Run workflow**.
The common job compiles shared modules, including the supplementary results.
Each of 41 parallel jobs checks one knot with 18 layers. The final job
imports the compiled modules from that run, checks the combined result
and audits the axioms of the lower bound and interval theorems.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The workflow uses temporary compiled artifacts. Rerun all jobs if they expire.

## Reproduction of the seven comparison targets

Use Lean 4.36.0 and the Mathlib commit in [lake-manifest.json](lake-manifest.json).
From the repository root, run the following on Linux with Git, Elan, Python 3
and bubblewrap configured for unprivileged user namespaces.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge BenchmarkSolution
bash scripts/verify-comparator.sh full
```

The seven deliberate theorem proof holes in Challenge are expected. No solution proof
may use a proof hole or an axiom beyond propext, Classical.choice and Quot.sound.
On push, **Verify Lean formalization** runs the default build and Comparator
on GitHub Actions. The full job uses the submitted seven-target configuration.
The core job runs `bash scripts/verify-comparator.sh core` on the original
six targets for diagnostics. Only the full job checks all seven together.
Use the output for the exact commit under review. A successful local check
does not imply registration by [Palomar](https://palomar-registry.org/).

## Supplementary policy construction

[PhysicalSelection](Witsenhausen/PhysicalSelection.lean) breaks ties using
decoder observations. [CountScore](Witsenhausen/CountScore.lean) expresses
the selection scores using countable infima and suprema.
[PrescribedPolicy](Witsenhausen/PrescribedPolicy.lean) states global optimality
of the resulting benchmark controls and relates their cost to the rational
series. This selection uses classical choice. It does not establish uniqueness
or provide a finite evaluation bound for the limiting pair.

These supplementary statements are separate from the seven comparison targets.
Check [Verify prescribed policy](https://github.com/dgaz52/witsenhausen/actions/workflows/policy.yml)
for the build and axiom audit on the relevant revision.

## Prior and related work

The chronology below concerns public manuscripts and source releases.
A manuscript date alone cannot establish discovery order. Some authors
write the effort weight as k², so their k = 0.2 corresponds to k = 1/25 here.

### Existence, structure and approximation

- [H. S. Witsenhausen (1968)](https://doi.org/10.1137/0306011) introduced
  the problem and proved existence of an optimal pair.
  [Wu and Verdú](https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc-2011/data/papers/1145.pdf)
  developed the optimal transport formulation.
- [Saldi, Yüksel and Linder](https://arxiv.org/abs/1511.04657) proved
  that finite-model approximations yield arbitrarily small excess cost.
  [Q. Zhu](https://arxiv.org/abs/2609.18992) studied finite-support
  approximations and optimal limits. [Lu and Li](https://arxiv.org/abs/2610.25853)
  studied the exact boundary of linear optimality.

### Constructive solutions and formalizations

- Zixuan He's [December 4](https://api.datacite.org/dois/10.5281/zenodo.24803502)
  and [December 10](https://api.datacite.org/dois/10.5281/zenodo.25040081)
  abstracts describe certified two-sided approximations and selection of
  an attaining law at the classical benchmark.
- Wentao Li and ChatGPT's [December 11 manuscript](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf)
  gives a convergent selection in §5 and a fast finite search in Theorem 6.1.
  The [December 12 Lean release](https://github.com/VictorLiwentao/witsenhausen-counterexample/tree/f7f1daf22ebe6c677921c6910c137c94a61e05e4)
  treats positive parameters, value bounds, a selected optimizer and paths
  describing all optima. Its [rational search](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/dec06ee30c4fd47e7fa9406110083f1748aea2f0/SolvedProblems/WitsenhausenExact.lean#L45-L56)
  accepts a complete list. The project proves such lists exist.
- [Joseph M. Shunia's December 12 formalization](https://github.com/jshunia/autoresearch/tree/92bc83aa2101a38cd76e77697200c143455795a7/ProofAtlas-422/lean)
  proves the value and globally optimal controls in the original variables.
  The project describes which finite-search estimates and applications
  of its abstract selection lemma are established in the paper.
- [Kaiqing Zhang](https://doi.org/10.5281/zenodo.25402366) independently
  constructs optimal controls with whole-sequence mean-square convergence
  and characterizes all optimal pairs. The [Lean development](https://github.com/kzhang66/kzhang66.github.io/blob/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean/selected/V14Theorem31.lean)
  includes rational computation and a bit-cost result in its own model.
  The [draft chronology](https://github.com/kzhang66/kzhang66.github.io/blob/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Witsenhausen-Counterexample/Previous%20versions/Timeline.md)
  records overlapping work before the public release. We do not claim
  priority for whole-sequence convergence or characterization of all optima.

### Benchmark certificates

The lower bound extends the residue relaxation credited in Chapter 10 to
Gökhan Mergen. The [updated note](https://www.gokhanmergen.com/agentic-information-theory/papers/witsenhausen-certified-lower-bound.html)
is by Gökhan Mergen, Vineeth S. Varma and Hassan Munif.
Related work includes [Munif, Mergen, Varma, Lasaulce and Zhu](https://github.com/hassanmunif/witsenhausen-scalar-certificates),
[Quartz, Shevchenko, De Sterck and Liu](https://arxiv.org/abs/2612.29310)
and their [refined numerical comparison](https://github.com/UnicornMayo/witsenhausen-counterexample/tree/0f0d8103cbfe31fa2babbee5d7fe004338ef4ee3/verification).
[Aram Valafar](https://github.com/Aram-Valafar/witsenhausen-counterexample)
reports uniqueness and a 30-place result at the classical benchmark.
Those external results are outside this repository's verification.
We do not claim the tightest numerical interval or uniqueness.

## Shared receiver and posterior estimates

The new lemmas do not change the benchmark theorem or the Palomar targets.
The push workflow checks the refinement modules and audits their named
theorems separately. A second job runs two interval arithmetic checks.
A successful arithmetic job does not certify the interval in Lean.

* The lower calculation uses the retained comparison, profile data and band
  geometry in [Valafar's global optimality analysis](https://github.com/Aram-Valafar/witsenhausen-counterexample/blob/21da23da3d27dd93b80acfa446b0d8491319ad6b/research/papers/global-optimality/global-optimality.tex).
  The receiver must serve both the retained source and its tails. The Lean
  arguments cover quadratic loss sharing, integration over the source and observations, profile control, a two-branch
  lower envelope and its integral. The application to the optimal signal,
  comparison data and numerical inequalities still require proofs.
* The upper calculation reads the two sender arrays of
  [Quartz et al.](https://arxiv.org/abs/2612.29310) after checking a pinned
  digest. The posterior estimates address the complex denominator.
  The continuum quadrature transfer, error bounds and numerical evaluation
  are outside the Lean result.

With those inputs the candidate interval has width below 9.06 × 10⁻³².
The exact conditional comparisons and rounding appear in
[BoundComparison.lean](Witsenhausen/BoundComparison.lean).
For a local replay use the pinned toolchain and Mathlib cache, then run
`lake env python3 scripts/check-refinements.py`. The numerical job in
[verify.yml](.github/workflows/verify.yml) lists the arithmetic commands.

## Authorship and review

David Ganz supplied the mathematical source and directed the project.
Claude, Codex and Gemini contributed Lean code. Codex prepared this module
edition and its comparison files. No human reviewed the formal statements
or proofs for accuracy. [formalization.yaml](formalization.yaml) records
the scope, automation and review status.

The verification scripts and workflow are adapted from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate)
under Apache-2.0.
