module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section


/-!
# Witsenhausen's Counterexample — Section 2.2: Gaussian Posterior Parametrization & MMSE Projection

This file formalizes the Gaussian posterior parametrization bounds, denominator floor via
Jensen's inequality, clipped decoder envelope and risk bound at zero, and the MMSE Pythagorean
projection identity from Chapter 2, Section 2.2 (and Section 4.2) of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Stirling lower bound & Gaussian moment kernel bound**:
   - `factorial_ge_div_exp_pow`: `(j / e)^j ≤ j!`
   - `abs_pow_mul_exp_neg_sq_div_two_sq_le` & `abs_pow_mul_exp_neg_sq_div_two_le`:
     `|t|^j e^{-t²/2} ≤ (j / e)^{j/2}`
   - `posterior_coeff_bound`: `|t|^j e^{-t²/2} / j! ≤ (√e / √j)^j ≤ weightD j`
   - `posterior_code_in_unit_cube`: `|E[e^{-F²/2} F^j] / j!| ≤ weightD j`
2. **Denominator lower bound via Jensen's inequality**:
   - `denomFloor H y = exp (-H (1 + |y|))`
   - `jensen_exp_lower_bound`: `exp (E[X]) ≤ E[exp X]`
   - `posterior_denom_ge_floor`: `denomFloor H y ≤ E[exp (y F - F²/2)]`
3. **Clipped decoder envelope and risk bound at zero**:
   - `clip`, `linearEnvelope`, `clippedDecoder`
   - `abs_clippedDecoder_le`: `|g_c(y)| ≤ 2|y| + B`
   - `clippedDecoder_risk_zero_le`: `E[g_c(V)²] ≤ 8 + 2 B²`
4. **MMSE Pythagorean / Projection Identity**:
   - `mmse_pythagorean`: `E[(F - G)²] = E[(F - M)²] + E[(M - G)²]`
-/

open MeasureTheory ProbabilityTheory Real

namespace Witsenhausen

/-! ### Section 1: Stirling lower bound & Gaussian moment kernel bound (Section 2.2) -/

/-- Elementary Stirling lower bound: `(j / e)^j ≤ j!` for all `j ≥ 1`
(obtained directly from the `j`-th term of the exponential series for `e^j`). -/
theorem factorial_ge_div_exp_pow (j : ℕ) (_hj : 1 ≤ j) :
    ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) := by
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hexp_pos : (0 : ℝ) < Real.exp (j : ℝ) := Real.exp_pos _
  have hterm : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
    Real.pow_div_factorial_le_exp (j : ℝ) hj_nn j
  have hmul : (j : ℝ) ^ j ≤ Real.exp (j : ℝ) * (j.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hterm
  have hexp_pow : (Real.exp 1) ^ j = Real.exp (j : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, hexp_pow]
  exact (div_le_iff₀ hexp_pos).mpr (by linarith)

/-- Squared Gaussian moment kernel bound: for all `t : ℝ` and `j ≥ 1`,
`(|t|^j * exp(-t² / 2))² ≤ (j / e)^j`. -/
theorem abs_pow_mul_exp_neg_sq_div_two_sq_le (t : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    (|t| ^ j * Real.exp (-t ^ 2 / 2)) ^ 2 ≤ ((j : ℝ) / Real.exp 1) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ne : (j : ℝ) ≠ 0 := ne_of_gt hj_pos
  have hexp_pos : (0 : ℝ) < Real.exp (j : ℝ) := Real.exp_pos _
  -- Rewrite LHS as (t^2)^j * exp(-t^2)
  have hlhs : (|t| ^ j * Real.exp (-t ^ 2 / 2)) ^ 2 = (t ^ 2) ^ j * Real.exp (-t ^ 2) := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, sq_abs, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hlhs]
  -- Rewrite RHS as j^j / exp(j)
  have hrhs : ((j : ℝ) / Real.exp 1) ^ j = (j : ℝ) ^ j / Real.exp (j : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
  rw [hrhs, le_div_iff₀ hexp_pos]
  -- Show ((t^2 / j) * exp(1 - t^2 / j))^j ≤ 1
  set x : ℝ := t ^ 2 / (j : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hstep : x * Real.exp (1 - x) ≤ 1 := by
    have h1 : x ≤ Real.exp (x - 1) := by
      have := Real.add_one_le_exp (x - 1)
      linarith
    have h2 : x * Real.exp (1 - x) ≤ Real.exp (x - 1) * Real.exp (1 - x) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at h2
    have h0 : x - 1 + (1 - x) = 0 := by ring
    rw [h0, Real.exp_zero] at h2
    exact h2
  have hpow : (x * Real.exp (1 - x)) ^ j ≤ 1 := by
    calc (x * Real.exp (1 - x)) ^ j ≤ 1 ^ j :=
          pow_le_pow_left₀ (mul_nonneg hx_nn (le_of_lt (Real.exp_pos _))) hstep j
      _ = 1 := one_pow j
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hexp_eq : (j : ℝ) * (1 - x) = (j : ℝ) - t ^ 2 := by
    simp only [x]
    field_simp [hj_ne]
  rw [hexp_eq] at hpow
  have hx_pow : x ^ j = (t ^ 2) ^ j / (j : ℝ) ^ j := by
    simp only [x, div_pow]
  rw [hx_pow, div_mul_eq_mul_div, div_le_one (pow_pos hj_pos j)] at hpow
  have hcombine : (t ^ 2) ^ j * Real.exp (-t ^ 2) * Real.exp (j : ℝ) =
      (t ^ 2) ^ j * Real.exp ((j : ℝ) - t ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hcombine]
  exact hpow

/-- Gaussian moment kernel bound: for all `t : ℝ` and `j ≥ 1`,
`|t|^j * exp(-t² / 2) ≤ (j / e)^(j / 2)`. -/
theorem abs_pow_mul_exp_neg_sq_div_two_le (t : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    |t| ^ j * Real.exp (-t ^ 2 / 2) ≤ ((j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ (j : ℝ) / Real.exp 1 := by positivity
  have hlhs_nn : 0 ≤ |t| ^ j * Real.exp (-t ^ 2 / 2) := by positivity
  have hrhs_nn : 0 ≤ ((j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2) := Real.rpow_nonneg hbase_nn _
  have hsq : (|t| ^ j * Real.exp (-t ^ 2 / 2)) ^ 2 ≤
      (((j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2)) ^ 2 := by
    have hrhs_sq : (((j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2)) ^ 2 = ((j : ℝ) / Real.exp 1) ^ j := by
      rw [← Real.rpow_natCast (((j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2)) 2,
          ← Real.rpow_mul hbase_nn]
      have hexp : (j : ℝ) / 2 * (2 : ℕ) = (j : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [hrhs_sq]
    exact abs_pow_mul_exp_neg_sq_div_two_sq_le t j hj
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-- Section 2.2 coefficient bound (first inequality): for all `t : ℝ` and `j ≥ 1`,
`|t|^j * exp(-t² / 2) / j! ≤ (√e / √j)^j`. -/
theorem posterior_coeff_bound_sqrt (t : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    (|t| ^ j * Real.exp (-t ^ 2 / 2)) / (j.factorial : ℝ) ≤
      (Real.sqrt (Real.exp 1) / Real.sqrt (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hbase_pos : 0 < ((j : ℝ) / Real.exp 1) ^ j := by positivity
  have hlhs_nn : 0 ≤ (|t| ^ j * Real.exp (-t ^ 2 / 2)) / (j.factorial : ℝ) := by positivity
  have hrhs_nn : 0 ≤ (Real.sqrt (Real.exp 1) / Real.sqrt (j : ℝ)) ^ j := by positivity
  have hsq : ((|t| ^ j * Real.exp (-t ^ 2 / 2)) / (j.factorial : ℝ)) ^ 2 ≤
      ((Real.sqrt (Real.exp 1) / Real.sqrt (j : ℝ)) ^ j) ^ 2 := by
    have hnum := abs_pow_mul_exp_neg_sq_div_two_sq_le t j hj
    have hden := factorial_ge_div_exp_pow j hj
    have hden_sq : (((j : ℝ) / Real.exp 1) ^ j) ^ 2 ≤ (j.factorial : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hbase_pos) hden 2
    have h1 : (|t| ^ j * Real.exp (-t ^ 2 / 2)) ^ 2 / (j.factorial : ℝ) ^ 2 ≤
        ((j : ℝ) / Real.exp 1) ^ j / (((j : ℝ) / Real.exp 1) ^ j) ^ 2 := by
      calc (|t| ^ j * Real.exp (-t ^ 2 / 2)) ^ 2 / (j.factorial : ℝ) ^ 2
          ≤ ((j : ℝ) / Real.exp 1) ^ j / (j.factorial : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ ((j : ℝ) / Real.exp 1) ^ j / (((j : ℝ) / Real.exp 1) ^ j) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hbase_pos) (sq_pos_of_pos hbase_pos) hden_sq
    have h2 : ((j : ℝ) / Real.exp 1) ^ j / (((j : ℝ) / Real.exp 1) ^ j) ^ 2 =
        ((Real.sqrt (Real.exp 1) / Real.sqrt (j : ℝ)) ^ j) ^ 2 := by
      rw [sq, div_mul_cancel_left₀ (ne_of_gt hbase_pos), ← inv_pow, inv_div,
          ← pow_mul, mul_comm j 2, pow_mul, div_pow (Real.sqrt (Real.exp 1)),
          Real.sq_sqrt (le_of_lt (Real.exp_pos 1)), Real.sq_sqrt (le_of_lt hj_pos)]
    rw [div_pow]
    linarith
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-- Comparison between the Gaussian moment bound `(√e / √j)^j` and the parametrization
weight `weightD j = (4 / ⌈√j⌉)^j` for `j ≥ 1`. -/
theorem sqrt_exp_div_sqrt_pow_le_weightD (j : ℕ) (hj : 1 ≤ j) :
    (Real.sqrt (Real.exp 1) / Real.sqrt (j : ℝ)) ^ j ≤ weightD j := by
  have hj_ne : j ≠ 0 := by omega
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (j : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hj_ge1
  have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have hceil_pos : (0 : ℝ) < (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) :=
    lt_of_lt_of_le hsqrt_pos (Nat.le_ceil _)
  have hceil_le : (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (le_of_lt hsqrt_pos)
    linarith
  have hsqrte_le : Real.sqrt (Real.exp 1) ≤ 2 := by
    have he : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.sqrt (Real.exp 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt he
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold weightD
  simp only [hj_ne, ↓reduceIte]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  rw [div_le_div_iff₀ hsqrt_pos hceil_pos]
  calc Real.sqrt (Real.exp 1) * (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ)
      ≤ 2 * (2 * Real.sqrt (j : ℝ)) :=
        mul_le_mul hsqrte_le hceil_le (le_of_lt hceil_pos) (by norm_num)
    _ = 4 * Real.sqrt (j : ℝ) := by ring

/-- Section 2.2 combined coefficient bound: for all `t : ℝ` and `j ≥ 1`,
`(|t|^j * exp(-t² / 2)) / j! ≤ (√e / √j)^j ≤ weightD j`. -/
theorem posterior_coeff_bound (t : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    (|t| ^ j * Real.exp (-t ^ 2 / 2)) / (j.factorial : ℝ) ≤ weightD j :=
  le_trans (posterior_coeff_bound_sqrt t j hj) (sqrt_exp_div_sqrt_pow_le_weightD j hj)

/-- Section 2.2: for any probability measure `μ`, measurable `F : Ω → ℝ`, and `j ≥ 1`,
the normalized posterior Taylor coefficient `E[e^{-F²/2} F^j] / j!` lies in `[-weightD j, weightD j]`. -/
theorem posterior_code_in_unit_cube {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (_hF : Measurable F) (j : ℕ) (hj : 1 ≤ j) :
    |(∫ ω, Real.exp (-(F ω) ^ 2 / 2) * (F ω) ^ j ∂μ) / (j.factorial : ℝ)| ≤ weightD j := by
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hbound : ∀ ω : Ω, ‖Real.exp (-(F ω) ^ 2 / 2) * (F ω) ^ j‖ ≤
      (j.factorial : ℝ) * weightD j := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, mul_comm]
    exact (div_le_iff₀ hfac_pos).mp (posterior_coeff_bound (F ω) j hj) |>.trans_eq (mul_comm _ _)
  have hint_norm : ‖∫ ω, Real.exp (-(F ω) ^ 2 / 2) * (F ω) ^ j ∂μ‖ ≤
      (j.factorial : ℝ) * weightD j := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω => Real.exp (-(F ω) ^ 2 / 2) * (F ω) ^ j)
      (C := (j.factorial : ℝ) * weightD j)
      (Filter.Eventually.of_forall hbound)
    simpa [Measure.real, measure_univ] using h
  rw [abs_div, abs_of_pos hfac_pos, div_le_iff₀ hfac_pos]
  rw [Real.norm_eq_abs] at hint_norm
  linarith

/-! ### Section 2: Denominator lower bound via Jensen's inequality (Section 2.2) -/

/-- Denominator floor `b(y) = exp(-H (1 + |y|))` from Section 2.2. -/
noncomputable def denomFloor (H y : ℝ) : ℝ :=
  Real.exp (-H * (1 + |y|))

/-- Jensen's inequality for `Real.exp` on a probability space:
`exp (E[X]) ≤ E[exp X]`. -/
theorem jensen_exp_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hexp : Integrable (fun ω => Real.exp (X ω)) μ) :
    Real.exp (∫ ω, X ω ∂μ) ≤ ∫ ω, Real.exp (X ω) ∂μ := by
  have h := convexOn_exp.map_integral_le
    (μ := μ) (f := X)
    Real.continuous_exp.continuousOn
    isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    hX
    hexp
  simpa using h

/-- Helper (Cauchy-Schwarz on a probability space): `(E[F])² ≤ E[F²]`. -/
lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ)
    (hF2 : Integrable (fun ω => (F ω) ^ 2) μ) :
    (∫ ω, F ω ∂μ) ^ 2 ≤ ∫ ω, (F ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, F ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (F ω - m) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hexpand : (fun ω => (F ω - m) ^ 2) = fun ω => (F ω) ^ 2 - 2 * m * F ω + m ^ 2 := by
    ext ω; ring
  rw [hexpand] at hnonneg
  have h1 : Integrable (fun ω => (F ω) ^ 2 - 2 * m * F ω) μ :=
    hF2.sub (hF.const_mul (2 * m))
  rw [integral_add h1 (integrable_const (m ^ 2)),
      integral_sub hF2 (hF.const_mul (2 * m)),
      integral_const_mul, integral_const] at hnonneg
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  nlinarith

/-- Section 2.2 denominator lower bound:
if `E[F²] ≤ 4 σ²` (`σ ≥ 0`) and `H ≥ 2 + 2 σ + 2 σ²`, then
`denomFloor H y ≤ E[exp(y F - F² / 2)]`. -/
theorem posterior_denom_ge_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {σ H y : ℝ}
    (hσ : 0 ≤ σ) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H)
    (hF : Integrable F μ) (hF2 : Integrable (fun ω => (F ω) ^ 2) μ)
    (hexp : Integrable (fun ω => Real.exp (y * F ω - (F ω) ^ 2 / 2)) μ)
    (hmom : ∫ ω, (F ω) ^ 2 ∂μ ≤ 4 * σ ^ 2) :
    denomFloor H y ≤ ∫ ω, Real.exp (y * F ω - (F ω) ^ 2 / 2) ∂μ := by
  have hX : Integrable (fun ω => y * F ω - (F ω) ^ 2 / 2) μ :=
    (hF.const_mul y).sub (hF2.div_const 2)
  have hjensen := jensen_exp_lower_bound μ hX hexp
  have hmean_sq : (∫ ω, F ω ∂μ) ^ 2 ≤ (2 * σ) ^ 2 := by
    have hcs := sq_integral_le_integral_sq μ hF hF2
    nlinarith
  have hmean_abs : |∫ ω, F ω ∂μ| ≤ 2 * σ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * σ)]
    exact Real.sqrt_le_sqrt hmean_sq
  have hint_eq : ∫ ω, (y * F ω - (F ω) ^ 2 / 2) ∂μ =
      y * (∫ ω, F ω ∂μ) - (∫ ω, (F ω) ^ 2 ∂μ) / 2 := by
    rw [integral_sub (hF.const_mul y) (hF2.div_const 2), integral_const_mul, integral_div]
  have hyF : -(2 * σ * |y|) ≤ y * (∫ ω, F ω ∂μ) := by
    have h1 : |y * (∫ ω, F ω ∂μ)| ≤ |y| * (2 * σ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hmean_abs (abs_nonneg y)
    have h2 := neg_abs_le (y * (∫ ω, F ω ∂μ))
    linarith
  have hexp_ge : -H * (1 + |y|) ≤ ∫ ω, (y * F ω - (F ω) ^ 2 / 2) ∂μ := by
    rw [hint_eq]
    have h2σ : 2 * σ ≤ H := by nlinarith
    have h2σ2 : 2 * σ ^ 2 ≤ H := by nlinarith
    have hterm1 : 2 * σ * |y| ≤ H * |y| := mul_le_mul_of_nonneg_right h2σ (abs_nonneg y)
    linarith
  unfold denomFloor
  exact le_trans (Real.exp_le_exp.mpr hexp_ge) hjensen

/-! ### Section 3: Clipped decoder envelope and risk bound at zero (Section 2.2) -/

/-- Symmetric clipping of `x` to `[-L, L]`. -/
def clip (L x : ℝ) : ℝ :=
  max (-L) (min L x)

/-- Linear growth envelope `L(y) = 2|y| + B` from Section 2.2. -/
def linearEnvelope (B y : ℝ) : ℝ :=
  2 * |y| + B

/-- Safeguarded (clipped and denominator-floored) decoder `g_c(y)` from Section 2.2. -/
noncomputable def clippedDecoder (B H : ℝ) (A A' : ℝ → ℝ) (y : ℝ) : ℝ :=
  clip (linearEnvelope B y) (A' y / max (denomFloor H y) (A y))

/-- Clipping to `[-L, L]` with `L ≥ 0` bounds the absolute value by `L`. -/
lemma abs_clip_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ L := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left (-L) _, max_le (by linarith) (min_le_left L x)⟩

/-- Section 2.2 linear envelope bound: for `B ≥ 0`, `|g_c(y)| ≤ 2|y| + B`. -/
theorem abs_clippedDecoder_le {B : ℝ} (hB : 0 ≤ B) (H : ℝ) (A A' : ℝ → ℝ) (y : ℝ) :
    |clippedDecoder B H A A' y| ≤ 2 * |y| + B := by
  unfold clippedDecoder
  have hL : 0 ≤ linearEnvelope B y := by
    unfold linearEnvelope
    positivity
  exact abs_clip_le hL _

/-- Measurability of `clippedDecoder` when `A` and `A'` are measurable. -/
lemma measurable_clippedDecoder (B H : ℝ) {A A' : ℝ → ℝ}
    (hA : Measurable A) (hA' : Measurable A') :
    Measurable (clippedDecoder B H A A') := by
  unfold clippedDecoder clip linearEnvelope denomFloor
  have hL : Measurable (fun y : ℝ => 2 * |y| + B) :=
    (measurable_const.mul continuous_abs.measurable).add measurable_const
  have hb : Measurable (fun y : ℝ => Real.exp (-H * (1 + |y|))) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_const.add continuous_abs.measurable))
  have hratio : Measurable (fun y : ℝ => A' y / max (Real.exp (-H * (1 + |y|))) (A y)) :=
    hA'.div (hb.max hA)
  exact hL.neg.max (hL.min hratio)

/-- Section 2.2 risk bound at zero: for `B ≥ 0` and measurable `A, A'`,
`R_c(0) = E[g_c(V)²] ≤ 8 + 2 B²`. -/
theorem clippedDecoder_risk_zero_le {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {A A' : ℝ → ℝ}
    (hA : Measurable A) (hA' : Measurable A') :
    ∫ v : ℝ, (clippedDecoder B H A A' v) ^ 2 ∂stdGauss ≤ 8 + 2 * B ^ 2 := by
  have hpt : ∀ v : ℝ, (clippedDecoder B H A A' v) ^ 2 ≤ 8 * v ^ 2 + 2 * B ^ 2 := by
    intro v
    have habs := abs_clippedDecoder_le hB H A A' v
    have hsq1 : (clippedDecoder B H A A' v) ^ 2 ≤ (2 * |v| + B) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (2 * |v| + B) ^ 2 ≤ 8 * v ^ 2 + 2 * B ^ 2 := by
      have hnonneg : 0 ≤ (2 * |v| - B) ^ 2 := sq_nonneg _
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith
    linarith
  have hint_rhs : Integrable (fun v : ℝ => 8 * v ^ 2 + 2 * B ^ 2) stdGauss :=
    (integrable_sq_stdGauss.const_mul 8).add (integrable_const (2 * B ^ 2))
  have hint_lhs : Integrable (fun v : ℝ => (clippedDecoder B H A A' v) ^ 2) stdGauss := by
    refine hint_rhs.mono' ((measurable_clippedDecoder B H hA hA').pow_const 2).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt v
  calc ∫ v : ℝ, (clippedDecoder B H A A' v) ^ 2 ∂stdGauss
      ≤ ∫ v : ℝ, (8 * v ^ 2 + 2 * B ^ 2) ∂stdGauss :=
        integral_mono hint_lhs hint_rhs hpt
    _ = 8 * (∫ v : ℝ, v ^ 2 ∂stdGauss) + ∫ _ : ℝ, 2 * B ^ 2 ∂stdGauss := by
        rw [integral_add (integrable_sq_stdGauss.const_mul 8) (integrable_const (2 * B ^ 2)),
            integral_const_mul]
    _ = 8 + 2 * B ^ 2 := by
        rw [integral_sq_stdGauss, integral_const]
        simp [Measure.real, measure_univ]

/-! ### Section 4: MMSE Pythagorean / Projection Identity (Sections 2.2 & 4.2) -/

/-- MMSE Pythagorean identity (integrability form):
if `F - M` and `M - G` are orthogonal in `L²(μ)`, then
`E[(F - G)²] = E[(F - M)²] + E[(M - G)²]`. -/
theorem mmse_pythagorean_of_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F M G : Ω → ℝ}
    (hFM : Integrable (fun ω => (F ω - M ω) ^ 2) μ)
    (hMG : Integrable (fun ω => (M ω - G ω) ^ 2) μ)
    (hcross : Integrable (fun ω => (F ω - M ω) * (M ω - G ω)) μ)
    (horth : ∫ ω, (F ω - M ω) * (M ω - G ω) ∂μ = 0) :
    ∫ ω, (F ω - G ω) ^ 2 ∂μ =
      (∫ ω, (F ω - M ω) ^ 2 ∂μ) + (∫ ω, (M ω - G ω) ^ 2 ∂μ) := by
  have hexpand : (fun ω => (F ω - G ω) ^ 2) =
      fun ω => (F ω - M ω) ^ 2 + 2 * ((F ω - M ω) * (M ω - G ω)) + (M ω - G ω) ^ 2 := by
    ext ω; ring
  rw [hexpand]
  have h12 : Integrable (fun ω => (F ω - M ω) ^ 2 + 2 * ((F ω - M ω) * (M ω - G ω))) μ :=
    hFM.add (hcross.const_mul 2)
  rw [integral_add h12 hMG, integral_add hFM (hcross.const_mul 2),
      integral_const_mul, horth, mul_zero, add_zero]

/-- MMSE Pythagorean / Projection Identity (`L²` form, Sections 2.2 & 4.2):
for `L²(μ)` random variables `F, M, G` satisfying `E[(F - M)(M - G)] = 0`,
`E[(F - G)²] = E[(F - M)²] + E[(M - G)²]`. -/
theorem mmse_pythagorean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F M G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hM : MemLp M 2 μ) (hG : MemLp G 2 μ)
    (horth : ∫ ω, (F ω - M ω) * (M ω - G ω) ∂μ = 0) :
    ∫ ω, (F ω - G ω) ^ 2 ∂μ =
      (∫ ω, (F ω - M ω) ^ 2 ∂μ) + (∫ ω, (M ω - G ω) ^ 2 ∂μ) := by
  have hFM_lp : MemLp (fun ω => F ω - M ω) 2 μ := hF.sub hM
  have hMG_lp : MemLp (fun ω => M ω - G ω) 2 μ := hM.sub hG
  exact mmse_pythagorean_of_integrable μ
    hFM_lp.integrable_sq
    hMG_lp.integrable_sq
    (hFM_lp.integrable_mul hMG_lp)
    horth

/-- MMSE optimality corollary: any `M` orthogonal to `M - G` achieves smaller or equal
mean squared error than `G`. -/
theorem mmse_le_of_orth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F M G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hM : MemLp M 2 μ) (hG : MemLp G 2 μ)
    (horth : ∫ ω, (F ω - M ω) * (M ω - G ω) ∂μ = 0) :
    ∫ ω, (F ω - M ω) ^ 2 ∂μ ≤ ∫ ω, (F ω - G ω) ^ 2 ∂μ := by
  rw [mmse_pythagorean μ hF hM hG horth]
  linarith [integral_nonneg (μ := μ) (fun ω => sq_nonneg (M ω - G ω))]

end Witsenhausen
