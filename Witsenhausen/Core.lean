module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-!
# Witsenhausen's Counterexample — Core Definitions and Basic Bounds

This file defines the scalar Gaussian Witsenhausen problem following David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026), Section 1 and Chapter 2.

* Source `X = σ * U` with `U ~ N(0, 1)` (i.e. `gaussianReal 0 1`), noise `V ~ N(0, 1)`
  independent of `U`, modeled on `ℝ × ℝ` with product measure `stdGaussProd = stdGauss.prod stdGauss`.
* Cost functional:
  `J k σ f g = ∫ p, (k * (f (σ * p.1) - σ * p.1) ^ 2 + (f (σ * p.1) - g (f (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd`.
* Optimal value `JStar k σ = sInf { c | ∃ f g, Measurable f ∧ Measurable g ∧ ... }`.
-/

open MeasureTheory ProbabilityTheory Real

namespace Witsenhausen

/-- Standard 1D Gaussian probability measure `N(0, 1)` on `ℝ`. -/
noncomputable def stdGauss : Measure ℝ := gaussianReal 0 1

/-- Independent pair `(U, V)` of standard Gaussians on `ℝ × ℝ`. -/
noncomputable def stdGaussProd : Measure (ℝ × ℝ) := stdGauss.prod stdGauss

instance : IsProbabilityMeasure stdGauss := by
  unfold stdGauss; infer_instance

instance : IsProbabilityMeasure stdGaussProd := by
  unfold stdGaussProd; infer_instance

/-- First-stage (encoder) quadratic control charge `A σ f = E[(f(σU) - σU)²]`. -/
noncomputable def firstCharge (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ u, (f (σ * u) - σ * u) ^ 2 ∂stdGauss

/-- Second-stage (decoder) quadratic estimation error `H σ f g = E[(f(σU) - g(f(σU) + V))²]`. -/
noncomputable def secondCharge (σ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (f (σ * p.1) - g (f (σ * p.1) + p.2)) ^ 2 ∂stdGaussProd

/-- Pointwise cost integrand on `(u, v) ∈ ℝ × ℝ`. -/
noncomputable def costIntegrand (k σ : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  k * (f (σ * p.1) - σ * p.1) ^ 2 + (f (σ * p.1) - g (f (σ * p.1) + p.2)) ^ 2

/-- Total Witsenhausen cost `J(k, σ; f, g) = E[k(f(σU) - σU)² + (f(σU) - g(f(σU) + V))²]`. -/
noncomputable def witsCost (k σ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, costIntegrand k σ f g p ∂stdGaussProd

/-- Admissibility of a measurable policy pair `(f, g)` at `(k, σ)`:
both stages have finite expectation (equivalently `costIntegrand` is integrable when `k ≥ 0`). -/
def Admissible (σ : ℝ) (f g : ℝ → ℝ) : Prop :=
  Measurable f ∧ Measurable g ∧
  Integrable (fun u => (f (σ * u) - σ * u) ^ 2) stdGauss ∧
  Integrable (fun p : ℝ × ℝ => (f (σ * p.1) - g (f (σ * p.1) + p.2)) ^ 2) stdGaussProd

/-- Optimal Witsenhausen cost `J_*(k, σ)` over all admissible measurable pairs `(f, g)`. -/
noncomputable def JStar (k σ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ f g, Admissible σ f g ∧ witsCost k σ f g = c }

/-- Standard Gaussian variance `E[U²] = 1`. -/
lemma integral_sq_stdGauss : ∫ u : ℝ, u ^ 2 ∂stdGauss = 1 := by
  have h := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_integral (by exact measurable_id.aemeasurable)] at h
  simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
  exact h

/-- `u ↦ u²` is integrable under `stdGauss`. -/
lemma integrable_sq_stdGauss : Integrable (fun u : ℝ => u ^ 2) stdGauss := by
  have h := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 2
  have h2 := h.integrable_sq
  simpa [stdGauss] using h2

/-- The zero policy pair `(0, 0)` is admissible for every `σ`. -/
lemma admissible_zero (σ : ℝ) : Admissible σ (fun _ => 0) (fun _ => 0) := by
  refine ⟨measurable_const, measurable_const, ?_, ?_⟩
  · have h : (fun u : ℝ => ((0 : ℝ) - σ * u) ^ 2) = fun u => σ ^ 2 * u ^ 2 := by
      ext u; ring
    rw [h]
    exact integrable_sq_stdGauss.const_mul (σ ^ 2)
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrable_zero _ _ _

/-- `firstCharge σ 0 = σ²`. -/
lemma firstCharge_zero (σ : ℝ) : firstCharge σ (fun _ => 0) = σ ^ 2 := by
  unfold firstCharge
  have h : (fun u : ℝ => ((0 : ℝ) - σ * u) ^ 2) = fun u => σ ^ 2 * u ^ 2 := by
    ext u; ring
  rw [h, integral_const_mul, integral_sq_stdGauss, mul_one]

/-- `secondCharge σ 0 0 = 0`. -/
lemma secondCharge_zero (σ : ℝ) : secondCharge σ (fun _ => 0) (fun _ => 0) = 0 := by
  unfold secondCharge
  simp

/-- Cost decomposition: for any admissible pair, `witsCost k σ f g = k * firstCharge σ f + secondCharge σ f g`. -/
lemma witsCost_eq_charges {k σ : ℝ} {f g : ℝ → ℝ} (h : Admissible σ f g) :
    witsCost k σ f g = k * firstCharge σ f + secondCharge σ f g := by
  rcases h with ⟨_, _, hf1, hf2⟩
  unfold witsCost costIntegrand firstCharge secondCharge
  have hf1_prod : Integrable (fun p : ℝ × ℝ => k * (f (σ * p.1) - σ * p.1) ^ 2) stdGaussProd := by
    have hcomp : Integrable (fun p : ℝ × ℝ => (f (σ * p.1) - σ * p.1) ^ 2) stdGaussProd :=
      hf1.comp_fst stdGauss
    exact hcomp.const_mul k
  rw [integral_add hf1_prod hf2]
  congr 1
  rw [integral_const_mul]
  unfold stdGaussProd
  rw [integral_prod _ (hf1.comp_fst stdGauss)]
  simp [Measure.real, measure_univ]

/-- The zero policy `(0, 0)` has cost `k * σ²`. -/
lemma witsCost_zero (k σ : ℝ) : witsCost k σ (fun _ => 0) (fun _ => 0) = k * σ ^ 2 := by
  rw [witsCost_eq_charges (admissible_zero σ), firstCharge_zero, secondCharge_zero, add_zero]

/-- `firstCharge σ f ≥ 0`. -/
lemma firstCharge_nonneg (σ : ℝ) (f : ℝ → ℝ) : 0 ≤ firstCharge σ f :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- `secondCharge σ f g ≥ 0`. -/
lemma secondCharge_nonneg (σ : ℝ) (f g : ℝ → ℝ) : 0 ≤ secondCharge σ f g :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- For `k ≥ 0`, every admissible pair has nonnegative cost. -/
lemma witsCost_nonneg {k σ : ℝ} (hk : 0 ≤ k) (f g : ℝ → ℝ) :
    0 ≤ witsCost k σ f g := by
  unfold witsCost costIntegrand
  exact integral_nonneg (fun p => add_nonneg (mul_nonneg hk (sq_nonneg _)) (sq_nonneg _))

/-- The cost set is bounded below by `0` when `k ≥ 0`. -/
lemma costSet_bddBelow {k σ : ℝ} (hk : 0 ≤ k) :
    BddBelow { c : ℝ | ∃ f g, Admissible σ f g ∧ witsCost k σ f g = c } :=
  ⟨0, by rintro c ⟨f, g, _, rfl⟩; exact witsCost_nonneg hk f g⟩

/-- The cost set is nonempty (witnessed by the zero policy). -/
lemma costSet_nonempty (k σ : ℝ) :
    { c : ℝ | ∃ f g, Admissible σ f g ∧ witsCost k σ f g = c }.Nonempty :=
  ⟨k * σ ^ 2, fun _ => 0, fun _ => 0, admissible_zero σ, witsCost_zero k σ⟩

/-- For `k ≥ 0`, `0 ≤ JStar k σ`. -/
lemma JStar_nonneg {k σ : ℝ} (hk : 0 ≤ k) : 0 ≤ JStar k σ :=
  le_csInf (costSet_nonempty k σ) (by rintro c ⟨f, g, _, rfl⟩; exact witsCost_nonneg hk f g)

/-- For `k ≥ 0`, `JStar k σ ≤ witsCost k σ f g` for every admissible `(f, g)`. -/
lemma JStar_le_witsCost {k σ : ℝ} (hk : 0 ≤ k) {f g : ℝ → ℝ} (h : Admissible σ f g) :
    JStar k σ ≤ witsCost k σ f g :=
  csInf_le (costSet_bddBelow hk) ⟨f, g, h, rfl⟩

/-- Zero-policy upper bound: `JStar k σ ≤ k * σ²` for `k ≥ 0`. -/
lemma JStar_le_zero_cost {k σ : ℝ} (hk : 0 ≤ k) : JStar k σ ≤ k * σ ^ 2 := by
  calc JStar k σ ≤ witsCost k σ (fun _ => 0) (fun _ => 0) :=
        JStar_le_witsCost hk (admissible_zero σ)
    _ = k * σ ^ 2 := witsCost_zero k σ

/-- Degenerate case `σ = 0`: `JStar k 0 = 0` for `k ≥ 0` (Section 2.1). -/
lemma JStar_sigma_zero {k : ℝ} (hk : 0 ≤ k) : JStar k 0 = 0 := by
  apply le_antisymm
  · simpa using JStar_le_zero_cost (σ := 0) hk
  · exact JStar_nonneg hk

/-- Degenerate case `k = 0`: `JStar 0 σ = 0` (Section 2.1). -/
lemma JStar_k_zero (σ : ℝ) : JStar 0 σ = 0 := by
  apply le_antisymm
  · simpa using JStar_le_zero_cost (k := 0) (σ := σ) le_rfl
  · exact JStar_nonneg le_rfl

/-- Constant policy `(d, d)` is admissible with cost `k * (d² + σ²)` — used for `k < 0` unboundedness. -/
lemma admissible_const (σ d : ℝ) : Admissible σ (fun _ => d) (fun _ => d) := by
  refine ⟨measurable_const, measurable_const, ?_, ?_⟩
  · have h : (fun u : ℝ => (d - σ * u) ^ 2) =
        fun u => d ^ 2 - 2 * d * σ * u + σ ^ 2 * u ^ 2 := by
      ext u; ring
    rw [h]
    have hu : Integrable (fun u : ℝ => u) stdGauss :=
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 1).integrable le_rfl
    exact ((integrable_const (d ^ 2)).sub (hu.const_mul (2 * d * σ))).add
      (integrable_sq_stdGauss.const_mul (σ ^ 2))
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrable_zero _ _ _

lemma firstCharge_const (σ d : ℝ) : firstCharge σ (fun _ => d) = d ^ 2 + σ ^ 2 := by
  unfold firstCharge
  have h : (fun u : ℝ => (d - σ * u) ^ 2) =
      fun u => d ^ 2 - 2 * d * σ * u + σ ^ 2 * u ^ 2 := by
    ext u; ring
  rw [h]
  have hu : Integrable (fun u : ℝ => u) stdGauss :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 1).integrable le_rfl
  have hint1 : Integrable (fun u : ℝ => d ^ 2 - 2 * d * σ * u) stdGauss :=
    (integrable_const (d ^ 2)).sub (hu.const_mul (2 * d * σ))
  rw [integral_add hint1 (integrable_sq_stdGauss.const_mul (σ ^ 2)),
      integral_sub (integrable_const (d ^ 2)) (hu.const_mul (2 * d * σ)),
      integral_const, integral_const_mul, integral_const_mul,
      integral_sq_stdGauss]
  have hu0 : ∫ u : ℝ, u ∂stdGauss = 0 := by
    simp [stdGauss]
  rw [hu0]
  simp [Measure.real, measure_univ]

lemma witsCost_const (k σ d : ℝ) :
    witsCost k σ (fun _ => d) (fun _ => d) = k * (d ^ 2 + σ ^ 2) := by
  rw [witsCost_eq_charges (admissible_const σ d), firstCharge_const]
  unfold secondCharge
  simp

/-- Section 2.1: For `k < 0`, the cost is unbounded below (matching constant states of growing magnitude). -/
theorem witsCost_unbounded_below_of_neg {k σ : ℝ} (hk : k < 0) (M : ℝ) :
    ∃ f g, Admissible σ f g ∧ witsCost k σ f g < M := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, k * (d ^ 2 + σ ^ 2) < M := by
    refine ⟨Real.sqrt (max 0 (M / k - σ ^ 2) + 1), ?_⟩
    have hnn : 0 ≤ max 0 (M / k - σ ^ 2) + 1 := by positivity
    rw [Real.sq_sqrt hnn]
    have h1 : M / k < max 0 (M / k - σ ^ 2) + 1 + σ ^ 2 := by
      have : M / k - σ ^ 2 ≤ max 0 (M / k - σ ^ 2) := le_max_right _ _
      linarith
    have h2 : k * (max 0 (M / k - σ ^ 2) + 1 + σ ^ 2) < k * (M / k) :=
      mul_lt_mul_of_neg_left h1 hk
    rwa [mul_div_cancel₀ _ (ne_of_lt hk)] at h2
  exact ⟨fun _ => d, fun _ => d, admissible_const σ d, by rw [witsCost_const]; exact hd⟩

/-- Affine policy pair `f(x) = a * x`, `g(y) = c * y` is admissible. -/
lemma admissible_linear (σ a c : ℝ) :
    Admissible σ (fun x => a * x) (fun y => c * y) := by
  refine ⟨measurable_const.mul measurable_id, measurable_const.mul measurable_id, ?_, ?_⟩
  · have h : (fun u : ℝ => (a * (σ * u) - σ * u) ^ 2) = fun u => ((a - 1) * σ) ^ 2 * u ^ 2 := by
      ext u; ring
    rw [h]
    exact integrable_sq_stdGauss.const_mul _
  · have h : (fun p : ℝ × ℝ => (a * (σ * p.1) - c * (a * (σ * p.1) + p.2)) ^ 2) =
        fun p => ((1 - c) * a * σ) ^ 2 * p.1 ^ 2 - 2 * ((1 - c) * a * σ * c) * (p.1 * p.2) +
          c ^ 2 * p.2 ^ 2 := by
      ext p; ring
    rw [h]
    have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) stdGaussProd :=
      integrable_sq_stdGauss.comp_fst stdGauss
    have h2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) stdGaussProd :=
      integrable_sq_stdGauss.comp_snd stdGauss
    have hu : Integrable (fun u : ℝ => u) stdGauss :=
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 1).integrable le_rfl
    have h12 : Integrable (fun p : ℝ × ℝ => p.1 * p.2) stdGaussProd :=
      hu.mul_prod hu
    exact ((h1.const_mul _).sub (h12.const_mul _)).add (h2.const_mul _)

/-- Exact cost of linear pair `(a * x, c * y)`:
`J(k, σ; a·, c·) = k(a-1)²σ² + (1-c)²a²σ² + c²`. -/
theorem witsCost_linear (k σ a c : ℝ) :
    witsCost k σ (fun x => a * x) (fun y => c * y) =
      k * (a - 1) ^ 2 * σ ^ 2 + (1 - c) ^ 2 * a ^ 2 * σ ^ 2 + c ^ 2 := by
  rw [witsCost_eq_charges (admissible_linear σ a c)]
  have h1 : firstCharge σ (fun x => a * x) = (a - 1) ^ 2 * σ ^ 2 := by
    unfold firstCharge
    have heq : (fun u : ℝ => (a * (σ * u) - σ * u) ^ 2) =
        fun u => ((a - 1) ^ 2 * σ ^ 2) * u ^ 2 := by ext u; ring
    rw [heq, integral_const_mul, integral_sq_stdGauss, mul_one]
  have h2 : secondCharge σ (fun x => a * x) (fun y => c * y) =
      (1 - c) ^ 2 * a ^ 2 * σ ^ 2 + c ^ 2 := by
    unfold secondCharge
    have heq : (fun p : ℝ × ℝ => (a * (σ * p.1) - c * (a * (σ * p.1) + p.2)) ^ 2) =
        fun p => ((1 - c) ^ 2 * a ^ 2 * σ ^ 2) * p.1 ^ 2 -
          (2 * (1 - c) * a * σ * c) * (p.1 * p.2) + c ^ 2 * p.2 ^ 2 := by
      ext p; ring
    rw [heq]
    have hp1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) stdGaussProd :=
      integrable_sq_stdGauss.comp_fst stdGauss
    have hp2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) stdGaussProd :=
      integrable_sq_stdGauss.comp_snd stdGauss
    have hu : Integrable (fun u : ℝ => u) stdGauss :=
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 1).integrable le_rfl
    have hp12 : Integrable (fun p : ℝ × ℝ => p.1 * p.2) stdGaussProd := hu.mul_prod hu
    have hterm1 : Integrable (fun p : ℝ × ℝ => (1 - c) ^ 2 * a ^ 2 * σ ^ 2 * p.1 ^ 2) stdGaussProd :=
      hp1.const_mul _
    have hterm2 : Integrable (fun p : ℝ × ℝ => 2 * (1 - c) * a * σ * c * (p.1 * p.2)) stdGaussProd :=
      hp12.const_mul _
    have hterm3 : Integrable (fun p : ℝ × ℝ => c ^ 2 * p.2 ^ 2) stdGaussProd :=
      hp2.const_mul _
    have hsub : Integrable (fun p : ℝ × ℝ =>
        (1 - c) ^ 2 * a ^ 2 * σ ^ 2 * p.1 ^ 2 - 2 * (1 - c) * a * σ * c * (p.1 * p.2)) stdGaussProd :=
      hterm1.sub hterm2
    rw [integral_add hsub hterm3,
        integral_sub hterm1 hterm2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have i1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂stdGaussProd = 1 := by
      unfold stdGaussProd
      rw [integral_prod _ hp1]
      simp [integral_sq_stdGauss]
    have i2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂stdGaussProd = 1 := by
      unfold stdGaussProd
      rw [integral_prod _ hp2]
      simp [integral_sq_stdGauss]
    have i12 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂stdGaussProd = 0 := by
      unfold stdGaussProd
      rw [integral_prod _ hp12]
      have hu0 : ∫ u : ℝ, u ∂stdGauss = 0 := by simp [stdGauss]
      have hin : ∀ x : ℝ, (∫ y : ℝ, x * y ∂stdGauss) = 0 := fun x => by
        rw [integral_const_mul, hu0, mul_zero]
      simp [hin]
    rw [i1, i2, i12]
    ring
  rw [h1, h2]
  ring

/-- Optimal linear decoder `c = a²σ² / (1 + a²σ²)` achieves cost
`k(a-1)²σ² + a²σ² / (1 + a²σ²)`. -/
theorem witsCost_linear_optDecoder (k σ a : ℝ) :
    witsCost k σ (fun x => a * x) (fun y => (a ^ 2 * σ ^ 2 / (1 + a ^ 2 * σ ^ 2)) * y) =
      k * (a - 1) ^ 2 * σ ^ 2 + a ^ 2 * σ ^ 2 / (1 + a ^ 2 * σ ^ 2) := by
  rw [witsCost_linear]
  have hden : (1 + a ^ 2 * σ ^ 2) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Classical benchmark linear upper bound: at `k = 1/25, σ = 5`, `a = 1` gives `J_* ≤ 25/26 < 0.962`
(in fact `a = 0` gives `1`, and optimal linear `a` gives `≈ 0.96`). -/
theorem JStar_benchmark_le_linear :
    JStar (1 / 25) 5 ≤ 25 / 26 := by
  have h := JStar_le_witsCost (k := 1 / 25) (σ := 5) (by norm_num)
    (admissible_linear 5 1 (25 / 26))
  rw [witsCost_linear] at h
  norm_num at h
  exact h

/-- Section 2.2: Any admissible pair doing at least as well as the zero pair (`J ≤ k σ²`)
satisfies the second-moment bound `E[f(σU)²] ≤ 4 σ²` (i.e. `‖f(X)‖₂ ≤ 2σ`). -/
theorem second_moment_bound_of_le_zero {k σ : ℝ} (hk : 0 < k) {f g : ℝ → ℝ}
    (hadm : Admissible σ f g) (hle : witsCost k σ f g ≤ k * σ ^ 2) :
    ∫ u, (f (σ * u)) ^ 2 ∂stdGauss ≤ 4 * σ ^ 2 := by
  have hch := witsCost_eq_charges (k := k) hadm
  have hsec := secondCharge_nonneg σ f g
  have hfirst : firstCharge σ f ≤ σ ^ 2 := by
    have : k * firstCharge σ f ≤ k * σ ^ 2 := by linarith
    exact le_of_mul_le_mul_left this hk
  -- Pointwise: f(σu)² ≤ 2(f(σu) - σu)² + 2(σu)²
  have hpt : ∀ u : ℝ, (f (σ * u)) ^ 2 ≤ 2 * (f (σ * u) - σ * u) ^ 2 + 2 * (σ ^ 2 * u ^ 2) := by
    intro u
    nlinarith [sq_nonneg (f (σ * u) - 2 * (σ * u))]
  have hint_rhs : Integrable (fun u : ℝ => 2 * (f (σ * u) - σ * u) ^ 2 + 2 * (σ ^ 2 * u ^ 2)) stdGauss :=
    (hadm.2.2.1.const_mul 2).add ((integrable_sq_stdGauss.const_mul (σ ^ 2)).const_mul 2)
  have hint_lhs : Integrable (fun u : ℝ => (f (σ * u)) ^ 2) stdGauss := by
    refine hint_rhs.mono' (hadm.1.comp (measurable_const.mul measurable_id) |>.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt u
  calc ∫ u, (f (σ * u)) ^ 2 ∂stdGauss
      ≤ ∫ u, (2 * (f (σ * u) - σ * u) ^ 2 + 2 * (σ ^ 2 * u ^ 2)) ∂stdGauss :=
        integral_mono hint_lhs hint_rhs hpt
    _ = 2 * firstCharge σ f + 2 * σ ^ 2 := by
        rw [integral_add (hadm.2.2.1.const_mul 2) ((integrable_sq_stdGauss.const_mul (σ ^ 2)).const_mul 2),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_sq_stdGauss]
        unfold firstCharge
        ring
    _ ≤ 2 * σ ^ 2 + 2 * σ ^ 2 := by linarith
    _ = 4 * σ ^ 2 := by ring

end Witsenhausen
