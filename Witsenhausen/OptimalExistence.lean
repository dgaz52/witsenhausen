module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.PosteriorGaussian
public import Witsenhausen.ValueCharges
public import Witsenhausen.Compactness
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section


/-!
# Witsenhausen's Counterexample — Section 2.2: Existence of a Globally Optimal Strategy Pair

This file proves the headline existence theorem of Chapter 2, Section 2.2 of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Smallest minimizing response `f_min` and upper bound `JStar k σ ≤ M_val k σ B H c`**:
   - `f_min`, `f_min_isMinOn`, `f_min_mono`, `measurable_f_min`
   - `admissible_f_min_g_c`, `witsCost_f_min_g_c`, `JStar_le_M_val`
2. **Posterior code of any admissible encoder & exact Gaussian ratio representation**:
   - `postCode`, `postCode_mem_codeCube`
   - `A_c_postCode_eq`, `A_c_deriv_postCode_eq`
   - `abs_postMean_le`, `g_c_postCode_eq_ratio`
   - `secondCharge_postCode_le`, `M_val_postCode_le_witsCost`
3. **Headline Theorems**:
   - `M_val_min_eq_JStar`: `M_val k σ B H c* = JStar k σ` for any minimizer `c*` of `M_val` on `CodeCube`
   - `exists_optimal_strategy_pair`: for every `k > 0` and `σ ≥ 0`, there exists an optimal measurable
     strategy pair `(f*, g*)` attaining `JStar k σ`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Smallest minimizing response `f_min` and upper bound `JStar ≤ M_val` -/

/-- Smallest global minimizer `f_min(x) = inf { t | t minimizes Q_c(x, ·) }`. -/
noncomputable def f_min (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t }

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `f_min k B H c x` is a global minimizer of `Q_c k B H c x`. -/
theorem f_min_isMinOn {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x : ℝ) :
    IsMinOn (Q_c k B H c x) Set.univ (f_min k B H c x) := by
  set S : Set ℝ := { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t }
  have hSne : S.Nonempty := exists_minimizer_Q_c hk hB H hc x
  have hSbdd : BddBelow S := by
    refine ⟨-(2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k)), fun t ht => ?_⟩
    have habs : |t| ≤ 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) :=
      minimizer_abs_le hk (by positivity) (R_c_nonneg B H c) (R_c_zero_le hB H hc) ht
    exact (abs_le.mp habs).1
  have hcont : Continuous (Q_c k B H c x) := by
    unfold Q_c condLoss
    exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add
      (continuous_R_c_in_t hB H hc)
  have hSclosed : IsClosed S := by
    have hSeq : S = ⋂ y : ℝ, { t : ℝ | Q_c k B H c x t ≤ Q_c k B H c x y } := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, IsMinOn, IsMinFilter,
        Filter.eventually_principal, Set.mem_univ, forall_true_left]
    rw [hSeq]
    exact isClosed_iInter fun y => isClosed_le hcont continuous_const
  exact hSclosed.csInf_mem hSne hSbdd

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `x ↦ f_min k B H c x` is monotone nondecreasing. -/
theorem f_min_mono {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Monotone (f_min k B H c) := by
  intro x₁ x₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact minimizer_mono hk (f_min_isMinOn hk hB H hc x₁) (f_min_isMinOn hk hB H hc x₂) hlt

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `f_min k B H c` is Borel measurable. -/
theorem measurable_f_min {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Measurable (f_min k B H c) :=
  (f_min_mono hk hB H hc).measurable

/-- Value of `Q_c` at `f_min` equals `m_c`. -/
lemma Q_c_f_min_eq_m_c {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x : ℝ) :
    Q_c k B H c x (f_min k B H c x) = m_c k B H c x := by
  have hmin := f_min_isMinOn hk hB H hc x
  unfold m_c
  apply le_antisymm
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact hmin (Set.mem_univ t)
  · exact csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H c x t⟩
      ⟨f_min k B H c x, rfl⟩

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `(f_min k B H c, g_c B H c)` is admissible. -/
theorem admissible_f_min_g_c {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H σ : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Admissible σ (f_min k B H c) (g_c B H c) := by
  have hf_meas : Measurable (f_min k B H c) := measurable_f_min hk hB H hc
  have hg_meas : Measurable (g_c B H c) := (continuous_g_c_in_y B H hc).measurable
  set C : ℝ := Real.sqrt ((8 + 2 * B ^ 2) / k)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨hf_meas, hg_meas, ?_, ?_⟩
  · -- First stage integrability: `(f_min(σu) - σu)² ≤ 2 σ² u² + 2 C²`
    have hrhs : Integrable (fun u : ℝ => 2 * σ ^ 2 * u ^ 2 + 2 * C ^ 2) stdGauss :=
      (integrable_sq_stdGauss.const_mul (2 * σ ^ 2)).add (integrable_const (2 * C ^ 2))
    refine hrhs.mono'
      (((hf_meas.comp (measurable_const.mul measurable_id)).sub
        (measurable_const.mul measurable_id)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsub : |f_min k B H c (σ * u) - σ * u| ≤ |σ * u| + C :=
      minimizer_sub_abs_le hk (by positivity) (R_c_nonneg B H c) (R_c_zero_le hB H hc)
        (f_min_isMinOn hk hB H hc (σ * u))
    have hsq1 : (f_min k B H c (σ * u) - σ * u) ^ 2 ≤ (|σ * u| + C) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
    have hsq2 : (|σ * u| + C) ^ 2 ≤ 2 * (σ * u) ^ 2 + 2 * C ^ 2 := by
      have h1 : |σ * u| ^ 2 = (σ * u) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|σ * u| - C)]
    nlinarith
  · -- Second stage integrability on `stdGaussProd`
    have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
        (f_min k B H c (σ * p.1) - g_c B H c (f_min k B H c (σ * p.1) + p.2)) ^ 2) := by
      have hf1 : Measurable (fun p : ℝ × ℝ => f_min k B H c (σ * p.1)) :=
        hf_meas.comp (measurable_const.mul measurable_fst)
      exact (hf1.sub (hg_meas.comp (hf1.add measurable_snd))).pow_const 2
    have hp1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) stdGaussProd :=
      integrable_sq_stdGauss.comp_fst stdGauss
    have hp2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) stdGaussProd :=
      integrable_sq_stdGauss.comp_snd stdGauss
    have hrhs : Integrable (fun p : ℝ × ℝ =>
        (108 * σ ^ 2) * p.1 ^ 2 + 12 * p.2 ^ 2 + 3 * (3 * C + B) ^ 2) stdGaussProd :=
      ((hp1.const_mul (108 * σ ^ 2)).add (hp2.const_mul 12)).add (integrable_const _)
    refine hrhs.mono' hmeas_prod.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hf_abs : |f_min k B H c (σ * p.1)| ≤ 2 * |σ * p.1| + C :=
      minimizer_abs_le hk (by positivity) (R_c_nonneg B H c) (R_c_zero_le hB H hc)
        (f_min_isMinOn hk hB H hc (σ * p.1))
    have hg_abs : |g_c B H c (f_min k B H c (σ * p.1) + p.2)| ≤
        2 * |f_min k B H c (σ * p.1) + p.2| + B :=
      abs_clippedDecoder_le hB H _ _ _
    have htri1 : |f_min k B H c (σ * p.1) - g_c B H c (f_min k B H c (σ * p.1) + p.2)| ≤
        |f_min k B H c (σ * p.1)| + |g_c B H c (f_min k B H c (σ * p.1) + p.2)| := abs_sub _ _
    have htri2 : |f_min k B H c (σ * p.1) + p.2| ≤ |f_min k B H c (σ * p.1)| + |p.2| :=
      abs_add_le _ _
    have hlin : |f_min k B H c (σ * p.1) - g_c B H c (f_min k B H c (σ * p.1) + p.2)| ≤
        6 * |σ * p.1| + 2 * |p.2| + (3 * C + B) := by linarith
    have hsq1 : (f_min k B H c (σ * p.1) - g_c B H c (f_min k B H c (σ * p.1) + p.2)) ^ 2 ≤
        (6 * |σ * p.1| + 2 * |p.2| + (3 * C + B)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlin 2
    have hsq2 : (6 * |σ * p.1| + 2 * |p.2| + (3 * C + B)) ^ 2 ≤
        3 * (6 * |σ * p.1|) ^ 2 + 3 * (2 * |p.2|) ^ 2 + 3 * (3 * C + B) ^ 2 := by
      nlinarith [sq_nonneg (6 * |σ * p.1| - 2 * |p.2|),
                 sq_nonneg (6 * |σ * p.1| - (3 * C + B)),
                 sq_nonneg (2 * |p.2| - (3 * C + B))]
    have h1 : |σ * p.1| ^ 2 = σ ^ 2 * p.1 ^ 2 := by rw [sq_abs]; ring
    have h2 : |p.2| ^ 2 = p.2 ^ 2 := sq_abs _
    nlinarith

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, the cost of `(f_min k B H c, g_c B H c)` equals
`M_val k σ B H c`. -/
theorem witsCost_f_min_g_c {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H σ : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    witsCost k σ (f_min k B H c) (g_c B H c) = M_val k σ B H c := by
  have hadm := admissible_f_min_g_c hk hB H σ hc
  have hcost_int : Integrable (costIntegrand k σ (f_min k B H c) (g_c B H c)) stdGaussProd := by
    unfold costIntegrand
    exact ((hadm.2.2.1.comp_fst stdGauss).const_mul k).add hadm.2.2.2
  unfold witsCost stdGaussProd
  rw [integral_prod _ hcost_int]
  unfold M_val
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  unfold costIntegrand
  have hv_int : Integrable (fun v : ℝ =>
      (f_min k B H c (σ * u) - g_c B H c (f_min k B H c (σ * u) + v)) ^ 2) stdGauss := by
    set t : ℝ := f_min k B H c (σ * u)
    have hcont : Continuous (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) :=
      (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
    have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
      (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact risk_integrand_le_majorant hB (abs_nonneg t) H c le_rfl v
  dsimp only
  rw [integral_add (integrable_const _) hv_int, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  change Q_c k B H c (σ * u) (f_min k B H c (σ * u)) = m_c k B H c (σ * u)
  exact Q_c_f_min_eq_m_c hk hB H hc (σ * u)

/-- Upper bound: for `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `JStar k σ ≤ M_val k σ B H c`. -/
theorem JStar_le_M_val {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H σ : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    JStar k σ ≤ M_val k σ B H c := by
  calc JStar k σ ≤ witsCost k σ (f_min k B H c) (g_c B H c) :=
        JStar_le_witsCost (le_of_lt hk) (admissible_f_min_g_c hk hB H σ hc)
    _ = M_val k σ B H c := witsCost_f_min_g_c hk hB H σ hc

/-! ### Section 2: Posterior code of any admissible encoder & Gaussian ratio representation -/

/-- Normalized posterior code `c_j(f)` of an encoder `f` at scale `σ`. -/
noncomputable def postCode (σ : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (∫ u : ℝ, Real.exp (-(f (σ * u)) ^ 2 / 2) * (f (σ * u)) ^ j ∂stdGauss) /
    ((j.factorial : ℝ) * weightD j)

/-- For any measurable `f`, `postCode σ f ∈ CodeCube`. -/
theorem postCode_mem_codeCube {σ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    postCode σ f ∈ CodeCube := by
  intro j _
  rw [Set.mem_Icc, ← abs_le]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · unfold postCode weightD
    simp only [Nat.factorial_zero, Nat.cast_one, ↓reduceIte, mul_one, div_one, pow_zero]
    have hbound : ∀ u : ℝ, ‖Real.exp (-(f (σ * u)) ^ 2 / 2)‖ ≤ 1 := by
      intro u
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (f (σ * u))])
    have hnorm := norm_integral_le_of_norm_le_const (μ := stdGauss)
      (Filter.Eventually.of_forall hbound)
    simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  · have hcube := posterior_code_in_unit_cube stdGauss (F := fun u => f (σ * u))
      (hf.comp (measurable_const.mul measurable_id)) j hj
    have hwd_pos : 0 < weightD j := weightD_pos j
    unfold postCode
    rw [← div_div, abs_div, abs_of_pos hwd_pos]
    exact (div_le_one hwd_pos).mpr hcube

/-- Helper: `exp(y * t - t²/2) = ∑' j, exp(-t²/2) * ((y * t)^j / j!)`. -/
lemma exp_mul_sub_sq_eq_tsum (y t : ℝ) :
    Real.exp (y * t - t ^ 2 / 2) =
      ∑' j : ℕ, Real.exp (-t ^ 2 / 2) * ((y * t) ^ j / (j.factorial : ℝ)) := by
  have hexp : Real.exp (y * t) = ∑' j : ℕ, (y * t) ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, ← hexp, ← Real.exp_add]
  congr 1
  ring

/-- Exact generating function identity for `postCode`:
`A_c (postCode σ f) y = ∫ u, exp (y * f(σu) - f(σu)² / 2) ∂stdGauss`. -/
theorem A_c_postCode_eq {σ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (y : ℝ) :
    A_c (postCode σ f) y =
      ∫ u : ℝ, Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2) ∂stdGauss := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hf.comp (measurable_const.mul measurable_id)
  let g : ℕ → ℝ → ℝ := fun j u =>
    Real.exp (-(f (σ * u)) ^ 2 / 2) * ((y * f (σ * u)) ^ j / (j.factorial : ℝ))
  have hg_bound : ∀ j u, ‖g j u‖ ≤ weightD j * |y| ^ j := by
    intro j u
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    simp only [g, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_pow, abs_of_pos hfac_pos]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · unfold weightD
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, ↓reduceIte]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (f (σ * u))])
    · have hcoeff := posterior_coeff_bound (f (σ * u)) j hj
      have heq : Real.exp (-(f (σ * u)) ^ 2 / 2) * ((|y| * |f (σ * u)|) ^ j / (j.factorial : ℝ)) =
          (|f (σ * u)| ^ j * Real.exp (-(f (σ * u)) ^ 2 / 2) / (j.factorial : ℝ)) * |y| ^ j := by
        rw [mul_pow]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg y) j)
  have hg_int : ∀ j, Integrable (g j) stdGauss := by
    intro j
    have hm : Measurable (g j) :=
      (Real.measurable_exp.comp ((hf_meas.pow_const 2).neg.div_const 2)).mul
        (((measurable_const.mul hf_meas).pow_const j).div_const _)
    exact (integrable_const (weightD j * |y| ^ j)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (hg_bound j))
  have hsum_norm : Summable (fun j : ℕ => ∫ u : ℝ, ‖g j u‖ ∂stdGauss) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => ?_) (summable_weightD_mul_abs_pow y)
    calc ∫ u : ℝ, ‖g j u‖ ∂stdGauss
        ≤ ∫ _ : ℝ, weightD j * |y| ^ j ∂stdGauss :=
          integral_mono (hg_int j).norm (integrable_const _) (hg_bound j)
      _ = weightD j * |y| ^ j := by simp [Measure.real, measure_univ]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_norm
  have hterm : ∀ j : ℕ, weightD j * postCode σ f j * y ^ j = ∫ u : ℝ, g j u ∂stdGauss := by
    intro j
    unfold postCode
    have hwd_ne : weightD j ≠ 0 := ne_of_gt (weightD_pos j)
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos j))
    have hsimp : weightD j *
        ((∫ u : ℝ, Real.exp (-(f (σ * u)) ^ 2 / 2) * (f (σ * u)) ^ j ∂stdGauss) /
          ((j.factorial : ℝ) * weightD j)) * y ^ j =
        (∫ u : ℝ, Real.exp (-(f (σ * u)) ^ 2 / 2) * (f (σ * u)) ^ j ∂stdGauss) *
          (y ^ j / (j.factorial : ℝ)) := by
      field_simp [hwd_ne, hfac_ne]
    rw [hsimp, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [g, mul_pow]
    ring
  unfold A_c
  simp_rw [hterm]
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact (exp_mul_sub_sq_eq_tsum y (f (σ * u))).symm

/-- Exact derivative generating function identity for `postCode`:
`A_c_deriv (postCode σ f) y = ∫ u, f(σu) * exp (y * f(σu) - f(σu)² / 2) ∂stdGauss`. -/
theorem A_c_deriv_postCode_eq {σ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (y : ℝ) :
    A_c_deriv (postCode σ f) y =
      ∫ u : ℝ, f (σ * u) * Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2) ∂stdGauss := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hf.comp (measurable_const.mul measurable_id)
  let g : ℕ → ℝ → ℝ := fun j u =>
    f (σ * u) * Real.exp (-(f (σ * u)) ^ 2 / 2) * ((y * f (σ * u)) ^ j / (j.factorial : ℝ))
  have hg_bound : ∀ j u, ‖g j u‖ ≤ ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |y| ^ j := by
    intro j u
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hcoeff := posterior_coeff_bound (f (σ * u)) (j + 1) (Nat.succ_pos j)
    have hfac_succ : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    simp only [g, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_pow, abs_of_pos hfac_pos]
    have heq : |f (σ * u)| * Real.exp (-(f (σ * u)) ^ 2 / 2) *
          ((|y| * |f (σ * u)|) ^ j / (j.factorial : ℝ)) =
        ((j + 1 : ℕ) : ℝ) *
          (|f (σ * u)| ^ (j + 1) * Real.exp (-(f (σ * u)) ^ 2 / 2) /
            ((j + 1).factorial : ℝ)) * |y| ^ j := by
      rw [hfac_succ, mul_pow, pow_succ']
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hj1, ne_of_gt hfac_pos]
      ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg (j + 1))
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) j)
  have hg_int : ∀ j, Integrable (g j) stdGauss := by
    intro j
    have hm : Measurable (g j) :=
      (hf_meas.mul (Real.measurable_exp.comp ((hf_meas.pow_const 2).neg.div_const 2))).mul
        (((measurable_const.mul hf_meas).pow_const j).div_const _)
    exact (integrable_const (((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |y| ^ j)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall (hg_bound j))
  have hsum_norm : Summable (fun j : ℕ => ∫ u : ℝ, ‖g j u‖ ∂stdGauss) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => ?_) (summable_succ_mul_weightD_mul_pow (abs_nonneg y))
    calc ∫ u : ℝ, ‖g j u‖ ∂stdGauss
        ≤ ∫ _ : ℝ, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |y| ^ j ∂stdGauss :=
          integral_mono (hg_int j).norm (integrable_const _) (hg_bound j)
      _ = ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |y| ^ j := by simp [Measure.real, measure_univ]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_norm
  have hterm : ∀ j : ℕ,
      ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * postCode σ f (j + 1) * y ^ j =
        ∫ u : ℝ, g j u ∂stdGauss := by
    intro j
    unfold postCode
    have hwd_ne : weightD (j + 1) ≠ 0 := ne_of_gt (weightD_pos (j + 1))
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos j))
    have hfac_succ : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : ((j + 1 : ℕ) : ℝ) * weightD (j + 1) *
        ((∫ u : ℝ, Real.exp (-(f (σ * u)) ^ 2 / 2) * (f (σ * u)) ^ (j + 1) ∂stdGauss) /
          (((j + 1).factorial : ℝ) * weightD (j + 1))) * y ^ j =
        (∫ u : ℝ, Real.exp (-(f (σ * u)) ^ 2 / 2) * (f (σ * u)) ^ (j + 1) ∂stdGauss) *
          (y ^ j / (j.factorial : ℝ)) := by
      rw [hfac_succ]
      field_simp [hwd_ne, hfac_ne, hj1_ne]
    rw [hsimp, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [g, mul_pow, pow_succ']
    ring
  unfold A_c_deriv
  simp_rw [hterm]
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have htsum : ∑' j : ℕ, g j u =
      f (σ * u) * (∑' j : ℕ, Real.exp (-(f (σ * u)) ^ 2 / 2) *
        ((y * f (σ * u)) ^ j / (j.factorial : ℝ))) := by
    rw [← tsum_mul_left]
    congr 1; ext j; simp only [g]; ring
  dsimp only
  rw [htsum, ← exp_mul_sub_sq_eq_tsum]

/-- Helper: `s * exp(-s / 2) ≤ 2` for all `s ≥ 0`. -/
lemma mul_exp_neg_div_two_le {s : ℝ} (_hs : 0 ≤ s) : s * Real.exp (-s / 2) ≤ 2 := by
  have h1 : s / 2 + 1 ≤ Real.exp (s / 2) := by
    have := Real.add_one_le_exp (s / 2)
    linarith
  have hexp_pos : 0 < Real.exp (s / 2) := Real.exp_pos _
  have hneg : Real.exp (-s / 2) = (Real.exp (s / 2))⁻¹ := by
    rw [show -s / 2 = -(s / 2) by ring, Real.exp_neg]
  rw [hneg, mul_inv_le_iff₀ hexp_pos]
  linarith

/-- Helper: `exp(y * t - t² / 2) ≤ exp(y² / 2)` for all `y, t : ℝ`. -/
lemma exp_mul_sub_sq_le (y t : ℝ) :
    Real.exp (y * t - t ^ 2 / 2) ≤ Real.exp (y ^ 2 / 2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (t - y)]

/-- Section 2.2 residual-tilt posterior bound: if `σ ≥ 0`, `f` is measurable with
`E[f(σU)²] ≤ 4 σ²`, then for every `y : ℝ`,
`|A_c_deriv (postCode σ f) y / A_c (postCode σ f) y| ≤ 2 |y| + 2 σ`. -/
theorem abs_postMean_le {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf : Measurable f)
    (hf2_int : Integrable (fun u : ℝ => (f (σ * u)) ^ 2) stdGauss)
    (hmom : ∫ u : ℝ, (f (σ * u)) ^ 2 ∂stdGauss ≤ 4 * σ ^ 2) (y : ℝ) :
    |A_c_deriv (postCode σ f) y / A_c (postCode σ f) y| ≤ 2 * |y| + 2 * σ := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hf.comp (measurable_const.mul measurable_id)
  have hf_int : Integrable (fun u : ℝ => f (σ * u)) stdGauss := by
    refine (hf2_int.add (integrable_const (1 : ℝ))).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    have h1 : |f (σ * u)| ≤ (f (σ * u)) ^ 2 + 1 := by
      have : |f (σ * u)| ^ 2 = (f (σ * u)) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|f (σ * u)| - 1)]
    exact h1
  set S : ℝ → ℝ := fun u => (f (σ * u) - y) ^ 2
  set w : ℝ → ℝ := fun u => Real.exp (-S u / 2)
  have hS_meas : Measurable S := (hf_meas.sub measurable_const).pow_const 2
  have hw_meas : Measurable w := Real.measurable_exp.comp (hS_meas.neg.div_const 2)
  have hw_pos : ∀ u, 0 < w u := fun u => Real.exp_pos _
  have hw_le1 : ∀ u, w u ≤ 1 := fun u => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (f (σ * u) - y)])
  have hw_int : Integrable w stdGauss :=
    (integrable_const (1 : ℝ)).mono' hw_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (le_of_lt (hw_pos u))]; exact hw_le1 u)
  have hS_int : Integrable S stdGauss := by
    have heq : S = fun u => (f (σ * u)) ^ 2 - 2 * y * f (σ * u) + y ^ 2 := by
      ext u; simp only [S]; ring
    rw [heq]
    exact (hf2_int.sub (hf_int.const_mul (2 * y))).add (integrable_const (y ^ 2))
  have hSw_int : Integrable (fun u => S u * w u) stdGauss := by
    refine (integrable_const (2 : ℝ)).mono' (hS_meas.mul hw_meas).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (hw_pos u)))]
    exact mul_exp_neg_div_two_le (sq_nonneg _)
  have hfw_int : Integrable (fun u => (f (σ * u) - y) * w u) stdGauss := by
    refine (hSw_int.add hw_int).mono' ((hf_meas.sub measurable_const).mul hw_meas).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos u)]
    have h1 : |f (σ * u) - y| ≤ (f (σ * u) - y) ^ 2 + 1 := by
      have : |f (σ * u) - y| ^ 2 = (f (σ * u) - y) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|f (σ * u) - y| - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (hw_pos u))
    simpa [S, add_mul] using h2
  -- Express A_c and A_c_deriv in terms of w
  have hw_rel : ∀ u, w u = Real.exp (-y ^ 2 / 2) * Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2) := by
    intro u
    simp only [w, S]
    rw [← Real.exp_add]
    congr 1; ring
  have hA_eq : ∫ u, w u ∂stdGauss = Real.exp (-y ^ 2 / 2) * A_c (postCode σ f) y := by
    rw [A_c_postCode_eq hf y, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hw_rel)
  have hA'_eq : ∫ u, f (σ * u) * w u ∂stdGauss =
      Real.exp (-y ^ 2 / 2) * A_c_deriv (postCode σ f) y := by
    rw [A_c_deriv_postCode_eq hf y, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hw_rel u]; ring
  -- Positivity of ∫ w
  have hexp_int : Integrable (fun u => Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2)) stdGauss := by
    have hm : Measurable (fun u => Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2)) :=
      Real.measurable_exp.comp ((measurable_const.mul hf_meas).sub ((hf_meas.pow_const 2).div_const 2))
    refine (integrable_const (Real.exp (y ^ 2 / 2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact exp_mul_sub_sq_le y (f (σ * u))
  have hA_pos : 0 < A_c (postCode σ f) y := by
    rw [A_c_postCode_eq hf y]
    have hfl := posterior_denom_ge_floor stdGauss hσ (le_refl (2 + 2 * σ + 2 * σ ^ 2))
      hf_int hf2_int hexp_int hmom
    exact lt_of_lt_of_le (Real.exp_pos _) hfl
  have hW_pos : 0 < ∫ u, w u ∂stdGauss := by
    rw [hA_eq]
    exact mul_pos (Real.exp_pos _) hA_pos
  -- Rewrite ratio - y
  set μ_post : ℝ := A_c_deriv (postCode σ f) y / A_c (postCode σ f) y
  have hratio_sub : μ_post - y = (∫ u, (f (σ * u) - y) * w u ∂stdGauss) / (∫ u, w u ∂stdGauss) := by
    have hmu : μ_post = (∫ u, f (σ * u) * w u ∂stdGauss) / (∫ u, w u ∂stdGauss) := by
      simp only [μ_post]
      rw [hA'_eq, hA_eq, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
    have hfw_split : ∫ u, (f (σ * u) - y) * w u ∂stdGauss =
        (∫ u, f (σ * u) * w u ∂stdGauss) - y * (∫ u, w u ∂stdGauss) := by
      have hfuw_int : Integrable (fun u => f (σ * u) * w u) stdGauss := by
        have heq : (fun u => f (σ * u) * w u) = fun u => (f (σ * u) - y) * w u + y * w u := by
          ext u; ring
        rw [heq]
        exact hfw_int.add (hw_int.const_mul y)
      have heq : (fun u => (f (σ * u) - y) * w u) = fun u => f (σ * u) * w u - y * w u := by
        ext u; ring
      rw [heq, integral_sub hfuw_int (hw_int.const_mul y), integral_const_mul]
    rw [hmu, hfw_split, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hW_pos)]
  -- Step 1: Weighted Cauchy-Schwarz: (μ_post - y)² ≤ (∫ S w) / (∫ w)
  have hcs : (μ_post - y) ^ 2 ≤ (∫ u, S u * w u ∂stdGauss) / (∫ u, w u ∂stdGauss) := by
    set c₀ : ℝ := μ_post - y
    have hnn : 0 ≤ ∫ u, ((f (σ * u) - y) - c₀) ^ 2 * w u ∂stdGauss :=
      integral_nonneg fun u => mul_nonneg (sq_nonneg _) (le_of_lt (hw_pos u))
    have hexpand : (fun u => ((f (σ * u) - y) - c₀) ^ 2 * w u) =
        fun u => S u * w u - 2 * c₀ * ((f (σ * u) - y) * w u) + c₀ ^ 2 * w u := by
      ext u; simp only [S]; ring
    rw [hexpand] at hnn
    have h12 : Integrable (fun u => S u * w u - 2 * c₀ * ((f (σ * u) - y) * w u)) stdGauss :=
      hSw_int.sub (hfw_int.const_mul (2 * c₀))
    rw [integral_add h12 (hw_int.const_mul (c₀ ^ 2)),
        integral_sub hSw_int (hfw_int.const_mul (2 * c₀)),
        integral_const_mul, integral_const_mul] at hnn
    have hfw_eq : ∫ u, (f (σ * u) - y) * w u ∂stdGauss = c₀ * ∫ u, w u ∂stdGauss := by
      rw [hratio_sub, div_mul_cancel₀ _ (ne_of_gt hW_pos)]
    rw [hfw_eq] at hnn
    have hmul : c₀ ^ 2 * (∫ u, w u ∂stdGauss) ≤ ∫ u, S u * w u ∂stdGauss := by nlinarith
    exact (le_div_iff₀ hW_pos).mpr hmul
  -- Step 2: Chebyshev decreasing-weight inequality: (∫ S w) / (∫ w) ≤ ∫ S
  have hcheb : (∫ u, S u * w u ∂stdGauss) / (∫ u, w u ∂stdGauss) ≤ ∫ u, S u ∂stdGauss := by
    rw [div_le_iff₀ hW_pos]
    have hprod_le : ∫ p : ℝ × ℝ, (S p.1 - S p.2) * (w p.1 - w p.2) ∂stdGaussProd ≤ 0 := by
      refine integral_nonpos fun p => ?_
      rcases le_total (S p.1) (S p.2) with hle | hle
      · have hw_ge : w p.2 ≤ w p.1 := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hw_ge)
      · have hw_le : w p.1 ≤ w p.2 := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr hw_le)
    have ht1 : Integrable (fun p : ℝ × ℝ => S p.1 * w p.1) stdGaussProd :=
      hSw_int.comp_fst stdGauss
    have ht2 : Integrable (fun p : ℝ × ℝ => S p.1 * w p.2) stdGaussProd :=
      hS_int.mul_prod hw_int
    have ht3 : Integrable (fun p : ℝ × ℝ => S p.2 * w p.1) stdGaussProd := by
      unfold stdGaussProd
      have := hw_int.mul_prod hS_int
      simpa [mul_comm] using this
    have ht4 : Integrable (fun p : ℝ × ℝ => S p.2 * w p.2) stdGaussProd :=
      hSw_int.comp_snd stdGauss
    have ht12 : Integrable (fun p : ℝ × ℝ => S p.1 * w p.1 - S p.1 * w p.2) stdGaussProd :=
      ht1.sub ht2
    have ht123 : Integrable (fun p : ℝ × ℝ => S p.1 * w p.1 - S p.1 * w p.2 - S p.2 * w p.1) stdGaussProd :=
      ht12.sub ht3
    have hexpand : (fun p : ℝ × ℝ => (S p.1 - S p.2) * (w p.1 - w p.2)) =
        fun p => ((S p.1 * w p.1 - S p.1 * w p.2) - S p.2 * w p.1) + S p.2 * w p.2 := by
      ext p; ring
    rw [hexpand, integral_add ht123 ht4, integral_sub ht12 ht3, integral_sub ht1 ht2] at hprod_le
    have i1 : ∫ p : ℝ × ℝ, S p.1 * w p.1 ∂stdGaussProd = ∫ u, S u * w u ∂stdGauss := by
      unfold stdGaussProd; rw [integral_prod _ ht1]; simp
    have i4 : ∫ p : ℝ × ℝ, S p.2 * w p.2 ∂stdGaussProd = ∫ u, S u * w u ∂stdGauss := by
      unfold stdGaussProd; rw [integral_prod _ ht4]; simp
    have i2 : ∫ p : ℝ × ℝ, S p.1 * w p.2 ∂stdGaussProd =
        (∫ u, S u ∂stdGauss) * (∫ u, w u ∂stdGauss) := by
      unfold stdGaussProd
      rw [integral_prod _ ht2]
      simp_rw [integral_const_mul]
      rw [integral_mul_const]
    have i3 : ∫ p : ℝ × ℝ, S p.2 * w p.1 ∂stdGaussProd =
        (∫ u, S u ∂stdGauss) * (∫ u, w u ∂stdGauss) := by
      unfold stdGaussProd
      rw [integral_prod _ ht3]
      simp_rw [integral_mul_const]
      rw [integral_const_mul, mul_comm]
    rw [i1, i2, i3, i4] at hprod_le
    linarith
  -- Step 3: Bound ∫ S ≤ (|y| + 2 σ)²
  have hS_le : ∫ u, S u ∂stdGauss ≤ (|y| + 2 * σ) ^ 2 := by
    have heq : S = fun u => (f (σ * u)) ^ 2 - 2 * y * f (σ * u) + y ^ 2 := by
      ext u; simp only [S]; ring
    have h12 : Integrable (fun u => (f (σ * u)) ^ 2 - 2 * y * f (σ * u)) stdGauss :=
      hf2_int.sub (hf_int.const_mul (2 * y))
    rw [heq]
    dsimp only
    rw [integral_add h12 (integrable_const (y ^ 2)),
        integral_sub hf2_int (hf_int.const_mul (2 * y)), integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hmean_sq : (∫ u, f (σ * u) ∂stdGauss) ^ 2 ≤ (2 * σ) ^ 2 := by
      have := sq_integral_le_integral_sq stdGauss hf_int hf2_int
      nlinarith
    have hmean_abs : |∫ u, f (σ * u) ∂stdGauss| ≤ 2 * σ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * σ)]
      exact Real.sqrt_le_sqrt hmean_sq
    have hcross : -2 * y * (∫ u, f (σ * u) ∂stdGauss) ≤ 2 * |y| * (2 * σ) := by
      have h1 : |y * (∫ u, f (σ * u) ∂stdGauss)| ≤ |y| * (2 * σ) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hmean_abs (abs_nonneg y)
      have h2 := neg_le_abs (y * (∫ u, f (σ * u) ∂stdGauss))
      linarith
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  -- Combine Steps 1-3
  have hsq : (μ_post - y) ^ 2 ≤ (|y| + 2 * σ) ^ 2 := le_trans (le_trans hcs hcheb) hS_le
  have habs_sub : |μ_post - y| ≤ |y| + 2 * σ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ |y| + 2 * σ)]
    exact Real.sqrt_le_sqrt hsq
  have htri : |μ_post| ≤ |μ_post - y| + |y| := by
    have : μ_post = (μ_post - y) + y := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  linarith

/-- For `σ ≥ 0`, `B ≥ 2 + 2 σ`, `H ≥ 2 + 2 σ + 2 σ²`, and any measurable `f` with
`E[f(σU)²] ≤ 4 σ²`, the safeguarded decoder `g_c B H (postCode σ f)` coincides everywhere with
the exact posterior mean ratio `A_c_deriv / A_c`. -/
theorem g_c_postCode_eq_ratio {σ B H : ℝ} (hσ : 0 ≤ σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hf2_int : Integrable (fun u : ℝ => (f (σ * u)) ^ 2) stdGauss)
    (hmom : ∫ u : ℝ, (f (σ * u)) ^ 2 ∂stdGauss ≤ 4 * σ ^ 2) (y : ℝ) :
    g_c B H (postCode σ f) y = A_c_deriv (postCode σ f) y / A_c (postCode σ f) y := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hf.comp (measurable_const.mul measurable_id)
  have hf_int : Integrable (fun u : ℝ => f (σ * u)) stdGauss := by
    refine (hf2_int.add (integrable_const (1 : ℝ))).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have : |f (σ * u)| ^ 2 = (f (σ * u)) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|f (σ * u)| - 1)]
  have hexp_int : Integrable (fun u => Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2)) stdGauss := by
    have hm : Measurable (fun u => Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2)) :=
      Real.measurable_exp.comp ((measurable_const.mul hf_meas).sub ((hf_meas.pow_const 2).div_const 2))
    refine (integrable_const (Real.exp (y ^ 2 / 2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact exp_mul_sub_sq_le y (f (σ * u))
  have hden : denomFloor H y ≤ A_c (postCode σ f) y := by
    rw [A_c_postCode_eq hf y]
    exact posterior_denom_ge_floor stdGauss hσ hH hf_int hf2_int hexp_int hmom
  have hratio_abs : |A_c_deriv (postCode σ f) y / A_c (postCode σ f) y| ≤ linearEnvelope B y := by
    have h1 := abs_postMean_le hσ hf hf2_int hmom y
    unfold linearEnvelope
    linarith
  unfold g_c clippedDecoder clip
  rw [max_eq_right hden]
  have hle : -(linearEnvelope B y) ≤ A_c_deriv (postCode σ f) y / A_c (postCode σ f) y ∧
      A_c_deriv (postCode σ f) y / A_c (postCode σ f) y ≤ linearEnvelope B y := abs_le.mp hratio_abs
  rw [min_eq_right hle.2, max_eq_right hle.1]

/-- Helper: `lintegral` representation of `secondCharge` via Fubini + Lebesgue translation invariance. -/
lemma lintegral_secondCharge_eq {σ : ℝ} {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f (σ * p.1) - h (f (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd =
      ∫⁻ y : ℝ, (∫⁻ u : ℝ,
        ENNReal.ofReal ((f (σ * u) - h y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u))) ∂stdGauss)
        ∂volume := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hf.comp (measurable_const.mul measurable_id)
  have hprod_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal ((f (σ * p.1) - h (f (σ * p.1) + p.2)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((hf_meas.comp measurable_fst).sub
        (hh.comp ((hf_meas.comp measurable_fst).add measurable_snd))).pow_const 2)
  unfold stdGaussProd
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  have hinner : ∀ u : ℝ,
      ∫⁻ v : ℝ, ENNReal.ofReal ((f (σ * u) - h (f (σ * u) + v)) ^ 2) ∂stdGauss =
        ∫⁻ y : ℝ, ENNReal.ofReal ((f (σ * u) - h y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u)))
          ∂volume := by
    intro u
    have hgauss : stdGauss = volume.withDensity (gaussianPDF 0 1) := by
      unfold stdGauss
      exact gaussianReal_of_var_ne_zero 0 (by norm_num)
    have hfv_meas : Measurable (fun v : ℝ => ENNReal.ofReal ((f (σ * u) - h (f (σ * u) + v)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (hh.comp (measurable_const.add measurable_id))).pow_const 2)
    rw [hgauss, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hfv_meas]
    simp only [Pi.mul_apply]
    rw [← lintegral_sub_right_eq_self
      (fun y => gaussianPDF 0 1 y * ENNReal.ofReal ((f (σ * u) - h (f (σ * u) + y)) ^ 2))
      (f (σ * u))]
    refine lintegral_congr fun y => ?_
    have hadd : f (σ * u) + (y - f (σ * u)) = y := by ring
    rw [hadd, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _), mul_comm]
  simp_rw [hinner]
  have hswap_meas : Measurable (Function.uncurry fun u y : ℝ =>
      ENNReal.ofReal ((f (σ * u) - h y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u)))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : ℝ × ℝ => (f (σ * p.1) - h p.2) ^ 2) :=
      ((hf_meas.comp measurable_fst).sub (hh.comp measurable_snd)).pow_const 2
    have h2 : Measurable (fun p : ℝ × ℝ => gaussianPDFReal 0 1 (p.2 - f (σ * p.1))) :=
      (measurable_gaussianPDFReal 0 1).comp (measurable_snd.sub (hf_meas.comp measurable_fst))
    exact h1.mul h2
  exact lintegral_lintegral_swap hswap_meas.aemeasurable

/-- MMSE optimality of the posterior decoder `g_c B H (postCode σ f)`:
for `k > 0`, `σ ≥ 0`, `B ≥ 2 + 2 σ`, `H ≥ 2 + 2 σ + 2 σ²`, and any admissible `(f, g)` with
`witsCost k σ f g ≤ k * σ²`, we have
`secondCharge σ f (g_c B H (postCode σ f)) ≤ secondCharge σ f g`
and `Admissible σ f (g_c B H (postCode σ f))`. -/
theorem secondCharge_postCode_le {k σ B H : ℝ} (hk : 0 < k) (hσ : 0 ≤ σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H)
    {f g : ℝ → ℝ} (hadm : Admissible σ f g) (hle : witsCost k σ f g ≤ k * σ ^ 2) :
    secondCharge σ f (g_c B H (postCode σ f)) ≤ secondCharge σ f g ∧
    Admissible σ f (g_c B H (postCode σ f)) := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hadm.1.comp (measurable_const.mul measurable_id)
  have hf2_int : Integrable (fun u : ℝ => (f (σ * u)) ^ 2) stdGauss := by
    have hrhs : Integrable (fun u : ℝ => 2 * (f (σ * u) - σ * u) ^ 2 + 2 * (σ ^ 2 * u ^ 2)) stdGauss :=
      (hadm.2.2.1.const_mul 2).add ((integrable_sq_stdGauss.const_mul (σ ^ 2)).const_mul 2)
    refine hrhs.mono' (hf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f (σ * u) - 2 * (σ * u))]
  have hmom : ∫ u : ℝ, (f (σ * u)) ^ 2 ∂stdGauss ≤ 4 * σ ^ 2 :=
    second_moment_bound_of_le_zero hk hadm hle
  set c : ℕ → ℝ := postCode σ f
  have hc : c ∈ CodeCube := postCode_mem_codeCube hadm.1
  set g_post : ℝ → ℝ := g_c B H c
  have hg_post_meas : Measurable g_post := (continuous_g_c_in_y B H hc).measurable
  -- Compare inner lintegrals for every fixed y : ℝ
  have hinner_le : ∀ y : ℝ,
      (∫⁻ u : ℝ,
        ENNReal.ofReal ((f (σ * u) - g_post y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u))) ∂stdGauss) ≤
      (∫⁻ u : ℝ,
        ENNReal.ofReal ((f (σ * u) - g y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u))) ∂stdGauss) := by
    intro y
    -- For any constant d : ℝ, (t - d)² * gaussianPDFReal 0 1 (y - t) is bounded on ℝ!
    have hkern_int : ∀ d : ℝ,
        Integrable (fun u : ℝ => (f (σ * u) - d) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u))) stdGauss := by
      intro d
      have hm : Measurable (fun u : ℝ => (f (σ * u) - d) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u))) :=
        ((hf_meas.sub measurable_const).pow_const 2).mul
          ((measurable_gaussianPDFReal 0 1).comp (measurable_const.sub hf_meas))
      set C_pdf : ℝ := (Real.sqrt (2 * Real.pi * 1))⁻¹
      have hC_nn : 0 ≤ C_pdf := by positivity
      refine (integrable_const (C_pdf * (4 + 2 * (y - d) ^ 2))).mono' hm.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _))]
      have hpdf : gaussianPDFReal 0 1 (y - f (σ * u)) =
          C_pdf * Real.exp (-(y - f (σ * u)) ^ 2 / 2) := by
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, sub_zero, mul_one, C_pdf]
      rw [hpdf]
      have hsq : (f (σ * u) - d) ^ 2 ≤ 2 * (y - f (σ * u)) ^ 2 + 2 * (y - d) ^ 2 := by
        nlinarith [sq_nonneg ((f (σ * u) - y) - (y - d))]
      have hterm1 : (y - f (σ * u)) ^ 2 * Real.exp (-(y - f (σ * u)) ^ 2 / 2) ≤ 2 :=
        mul_exp_neg_div_two_le (sq_nonneg _)
      have hterm2 : Real.exp (-(y - f (σ * u)) ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y - f (σ * u))])
      have hexp_bound : (f (σ * u) - d) ^ 2 * Real.exp (-(y - f (σ * u)) ^ 2 / 2) ≤
          4 + 2 * (y - d) ^ 2 := by
        have h1 : (f (σ * u) - d) ^ 2 * Real.exp (-(y - f (σ * u)) ^ 2 / 2) ≤
            (2 * (y - f (σ * u)) ^ 2 + 2 * (y - d) ^ 2) * Real.exp (-(y - f (σ * u)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos _))
        nlinarith
      calc (f (σ * u) - d) ^ 2 * (C_pdf * Real.exp (-(y - f (σ * u)) ^ 2 / 2))
          = C_pdf * ((f (σ * u) - d) ^ 2 * Real.exp (-(y - f (σ * u)) ^ 2 / 2)) := by ring
        _ ≤ C_pdf * (4 + 2 * (y - d) ^ 2) := mul_le_mul_of_nonneg_left hexp_bound hC_nn
    rw [← ofReal_integral_eq_lintegral_ofReal (hkern_int (g_post y))
          (Filter.Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _)),
        ← ofReal_integral_eq_lintegral_ofReal (hkern_int (g y))
          (Filter.Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _))]
    apply ENNReal.ofReal_le_ofReal
    -- Completing the square at d = g_post y = A_c_deriv c y / A_c c y
    have hgp_eq : g_post y = A_c_deriv c y / A_c c y :=
      g_c_postCode_eq_ratio hσ hB hH hadm.1 hf2_int hmom y
    set K : ℝ := (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-y ^ 2 / 2)
    have hK_pos : 0 < K := by
      have : 0 < 2 * Real.pi * 1 := by linarith [Real.pi_pos]
      positivity
    have hpdf_eq : ∀ u : ℝ, gaussianPDFReal 0 1 (y - f (σ * u)) =
        K * Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2) := by
      intro u
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, sub_zero, mul_one, K]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hw_int : Integrable (fun u => gaussianPDFReal 0 1 (y - f (σ * u))) stdGauss := by
      have hm : Measurable (fun u => gaussianPDFReal 0 1 (y - f (σ * u))) :=
        (measurable_gaussianPDFReal 0 1).comp (measurable_const.sub hf_meas)
      refine (integrable_const (Real.sqrt (2 * Real.pi * 1))⁻¹).mono' hm.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, sub_zero, mul_one]
      have h2 : Real.exp (-(y - f (σ * u)) ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y - f (σ * u))])
      have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi * 1))⁻¹ := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left h2 hinv_nn
    have hfw_int : Integrable (fun u => f (σ * u) * gaussianPDFReal 0 1 (y - f (σ * u))) stdGauss := by
      refine ((hkern_int 0).add hw_int).mono'
        (hf_meas.mul ((measurable_gaussianPDFReal 0 1).comp (measurable_const.sub hf_meas))).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      have h1 : |f (σ * u)| ≤ (f (σ * u) - 0) ^ 2 + 1 := by
        have : |f (σ * u)| ^ 2 = (f (σ * u)) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|f (σ * u)| - 1)]
      have h2 := mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 (y - f (σ * u)))
      simpa [add_mul] using h2
    have hW_eq : ∫ u, gaussianPDFReal 0 1 (y - f (σ * u)) ∂stdGauss = K * A_c c y := by
      rw [A_c_postCode_eq hadm.1 y, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hpdf_eq)
    have hFW_eq : ∫ u, f (σ * u) * gaussianPDFReal 0 1 (y - f (σ * u)) ∂stdGauss = K * A_c_deriv c y := by
      rw [A_c_deriv_postCode_eq hadm.1 y, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hpdf_eq u]; ring
    have hA_ne : A_c c y ≠ 0 := by
      have hf_int : Integrable (fun u : ℝ => f (σ * u)) stdGauss := by
        refine (hf2_int.add (integrable_const (1 : ℝ))).mono' hf_meas.aestronglyMeasurable ?_
        filter_upwards with u
        rw [Real.norm_eq_abs]
        simp only [Pi.add_apply]
        have : |f (σ * u)| ^ 2 = (f (σ * u)) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|f (σ * u)| - 1)]
      have hexp_int : Integrable (fun u => Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2)) stdGauss := by
        have hm : Measurable (fun u => Real.exp (y * f (σ * u) - (f (σ * u)) ^ 2 / 2)) :=
          Real.measurable_exp.comp ((measurable_const.mul hf_meas).sub ((hf_meas.pow_const 2).div_const 2))
        refine (integrable_const (Real.exp (y ^ 2 / 2))).mono' hm.aestronglyMeasurable ?_
        filter_upwards with u
        rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        exact exp_mul_sub_sq_le y (f (σ * u))
      rw [A_c_postCode_eq hadm.1 y]
      exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _)
        (posterior_denom_ge_floor stdGauss hσ hH hf_int hf2_int hexp_int hmom))
    have horth : ∫ u, (f (σ * u) - g_post y) * gaussianPDFReal 0 1 (y - f (σ * u)) ∂stdGauss = 0 := by
      have heq : (fun u => (f (σ * u) - g_post y) * gaussianPDFReal 0 1 (y - f (σ * u))) =
          fun u => f (σ * u) * gaussianPDFReal 0 1 (y - f (σ * u)) -
            g_post y * gaussianPDFReal 0 1 (y - f (σ * u)) := by ext u; ring
      rw [heq, integral_sub hfw_int (hw_int.const_mul (g_post y)), integral_const_mul,
          hFW_eq, hW_eq, hgp_eq]
      field_simp [hA_ne]
      ring
    -- Expand (f - g y)² = (f - g_post y)² + 2(g_post y - g y)(f - g_post y) + (g_post y - g y)²
    have hexpand : (fun u => (f (σ * u) - g y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u))) =
        fun u =>
          ((f (σ * u) - g_post y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u)) +
            (2 * (g_post y - g y)) * ((f (σ * u) - g_post y) * gaussianPDFReal 0 1 (y - f (σ * u)))) +
          (g_post y - g y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u)) := by
      ext u; ring
    have hcross_int : Integrable (fun u =>
        (f (σ * u) - g_post y) * gaussianPDFReal 0 1 (y - f (σ * u))) stdGauss := by
      have heq : (fun u => (f (σ * u) - g_post y) * gaussianPDFReal 0 1 (y - f (σ * u))) =
          fun u => f (σ * u) * gaussianPDFReal 0 1 (y - f (σ * u)) -
            g_post y * gaussianPDFReal 0 1 (y - f (σ * u)) := by ext u; ring
      rw [heq]
      exact hfw_int.sub (hw_int.const_mul (g_post y))
    have h12_int : Integrable (fun u =>
        (f (σ * u) - g_post y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u)) +
          (2 * (g_post y - g y)) *
            ((f (σ * u) - g_post y) * gaussianPDFReal 0 1 (y - f (σ * u)))) stdGauss :=
      (hkern_int (g_post y)).add (hcross_int.const_mul _)
    rw [hexpand,
        integral_add h12_int (hw_int.const_mul _),
        integral_add (hkern_int (g_post y)) (hcross_int.const_mul _),
        integral_const_mul, horth, mul_zero, add_zero]
    have hnn : 0 ≤ ∫ u, (g_post y - g y) ^ 2 * gaussianPDFReal 0 1 (y - f (σ * u)) ∂stdGauss :=
      integral_nonneg fun u => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 _)
    linarith
  -- Integrate over y : ℝ to compare lintegrals on stdGaussProd
  have hlint_le :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f (σ * p.1) - g_post (f (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd ≤
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f (σ * p.1) - g (f (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd := by
    rw [lintegral_secondCharge_eq hadm.1 hg_post_meas, lintegral_secondCharge_eq hadm.1 hadm.2.1]
    exact lintegral_mono hinner_le
  -- Deduce integrability of the g_post second-stage integrand
  have hg_post_meas_prod : Measurable (fun p : ℝ × ℝ =>
      (f (σ * p.1) - g_post (f (σ * p.1) + p.2)) ^ 2) :=
    ((hf_meas.comp measurable_fst).sub
      (hg_post_meas.comp ((hf_meas.comp measurable_fst).add measurable_snd))).pow_const 2
  have hfin_g : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal ((f (σ * p.1) - g (f (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd < ⊤ := by
    have h := hadm.2.2.2.2
    unfold HasFiniteIntegral at h
    convert h using 1
    refine lintegral_congr fun p => ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hfin_gp : HasFiniteIntegral (fun p : ℝ × ℝ =>
      (f (σ * p.1) - g_post (f (σ * p.1) + p.2)) ^ 2) stdGaussProd := by
    unfold HasFiniteIntegral
    have heq : (∫⁻ p : ℝ × ℝ, ‖(f (σ * p.1) - g_post (f (σ * p.1) + p.2)) ^ 2‖ₑ ∂stdGaussProd) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f (σ * p.1) - g_post (f (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd := by
      refine lintegral_congr fun p => Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [heq]
    exact lt_of_le_of_lt hlint_le hfin_g
  have hgp_int : Integrable (fun p : ℝ × ℝ =>
      (f (σ * p.1) - g_post (f (σ * p.1) + p.2)) ^ 2) stdGaussProd :=
    ⟨hg_post_meas_prod.aestronglyMeasurable, hfin_gp⟩
  refine ⟨?_, hadm.1, hg_post_meas, hadm.2.2.1, hgp_int⟩
  unfold secondCharge
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hg_post_meas_prod.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hadm.2.2.2.aestronglyMeasurable]
  exact ENNReal.toReal_mono (ne_of_lt hfin_g) hlint_le

/-- Key reduction inequality: for `k > 0`, `σ ≥ 0`, `B ≥ 2 + 2 σ`, `H ≥ 2 + 2 σ + 2 σ²`, and
any admissible `(f, g)` with `witsCost k σ f g ≤ k * σ²`,
`M_val k σ B H (postCode σ f) ≤ witsCost k σ f g`. -/
theorem M_val_postCode_le_witsCost {k σ B H : ℝ} (hk : 0 < k) (hσ : 0 ≤ σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H)
    {f g : ℝ → ℝ} (hadm : Admissible σ f g) (hle : witsCost k σ f g ≤ k * σ ^ 2) :
    M_val k σ B H (postCode σ f) ≤ witsCost k σ f g := by
  have hB0 : 0 ≤ B := by linarith
  have hc : postCode σ f ∈ CodeCube := postCode_mem_codeCube hadm.1
  obtain ⟨hsec_le, hadm_post⟩ := secondCharge_postCode_le hk hσ hB hH hadm hle
  -- Step 1: witsCost k σ f (g_c B H (postCode σ f)) ≤ witsCost k σ f g
  have hcost_le : witsCost k σ f (g_c B H (postCode σ f)) ≤ witsCost k σ f g := by
    rw [witsCost_eq_charges hadm_post, witsCost_eq_charges hadm]
    linarith
  -- Step 2: M_val k σ B H (postCode σ f) ≤ witsCost k σ f (g_c B H (postCode σ f))
  have hcost_int : Integrable (costIntegrand k σ f (g_c B H (postCode σ f))) stdGaussProd := by
    unfold costIntegrand
    exact ((hadm_post.2.2.1.comp_fst stdGauss).const_mul k).add hadm_post.2.2.2
  have hcost_eq : witsCost k σ f (g_c B H (postCode σ f)) =
      ∫ u : ℝ, Q_c k B H (postCode σ f) (σ * u) (f (σ * u)) ∂stdGauss := by
    unfold witsCost stdGaussProd
    rw [integral_prod _ hcost_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold costIntegrand
    have hv_int : Integrable (fun v : ℝ =>
        (f (σ * u) - g_c B H (postCode σ f) (f (σ * u) + v)) ^ 2) stdGauss := by
      set t : ℝ := f (σ * u)
      have hcont : Continuous (fun v : ℝ => (t - g_c B H (postCode σ f) (t + v)) ^ 2) :=
        (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
      have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
        (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
      refine hmaj.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB0 (abs_nonneg t) H (postCode σ f) le_rfl v
    dsimp only
    rw [integral_add (integrable_const _) hv_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  have hm_int : Integrable (fun u : ℝ => m_c k B H (postCode σ f) (σ * u)) stdGauss := by
    have hcont : Continuous (fun u : ℝ => m_c k B H (postCode σ f) (σ * u)) :=
      (continuous_m_c_in_x hk hB0 H hc).comp (continuous_const.mul continuous_id)
    have hmaj : Integrable (fun u : ℝ => k * σ ^ 2 * u ^ 2 + (8 + 2 * B ^ 2)) stdGauss :=
      (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (m_c_nonneg (le_of_lt hk) B H (postCode σ f) (σ * u))]
    have := m_c_le (le_of_lt hk) hB0 H hc (σ * u)
    have hsq : k * (σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
    linarith
  have hQ_int : Integrable (fun u : ℝ => Q_c k B H (postCode σ f) (σ * u) (f (σ * u))) stdGauss := by
    have h1 := hcost_int.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    unfold costIntegrand
    have hv_int : Integrable (fun v : ℝ =>
        (f (σ * u) - g_c B H (postCode σ f) (f (σ * u) + v)) ^ 2) stdGauss := by
      set t : ℝ := f (σ * u)
      have hcont : Continuous (fun v : ℝ => (t - g_c B H (postCode σ f) (t + v)) ^ 2) :=
        (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
      have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
        (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
      refine hmaj.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB0 (abs_nonneg t) H (postCode σ f) le_rfl v
    dsimp only
    rw [integral_add (integrable_const _) hv_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  have hM_le : M_val k σ B H (postCode σ f) ≤ witsCost k σ f (g_c B H (postCode σ f)) := by
    rw [hcost_eq]
    unfold M_val
    refine integral_mono hm_int hQ_int fun u => ?_
    unfold m_c
    exact csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H _ _ t⟩
      ⟨f (σ * u), rfl⟩
  exact le_trans hM_le hcost_le

/-! ### Section 3: Headline Theorems (Chapter 2, Section 2.2) -/

/-- **Headline Identity (Section 2.2)**: for `k > 0`, `σ ≥ 0`, `B ≥ 2 + 2 σ`, `H ≥ 2 + 2 σ + 2 σ²`,
any minimizer `c*` of `M_val k σ B H` on `CodeCube` satisfies `M_val k σ B H c* = JStar k σ`. -/
theorem M_val_min_eq_JStar {k σ B H : ℝ} (hk : 0 < k) (hσ : 0 ≤ σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H)
    {cStar : ℕ → ℝ} (hcStar : cStar ∈ CodeCube)
    (hmin : IsMinOn (M_val k σ B H) CodeCube cStar) :
    M_val k σ B H cStar = JStar k σ := by
  have hB0 : 0 ≤ B := by linarith
  apply le_antisymm
  · unfold JStar
    refine le_csInf (costSet_nonempty k σ) ?_
    rintro _ ⟨f, g, hadm, rfl⟩
    by_cases hle : witsCost k σ f g ≤ k * σ ^ 2
    · calc M_val k σ B H cStar
          ≤ M_val k σ B H (postCode σ f) := hmin (postCode_mem_codeCube hadm.1)
        _ ≤ witsCost k σ f g := M_val_postCode_le_witsCost hk hσ hB hH hadm hle
    · push Not at hle
      have hzero_le : witsCost k σ (fun _ => 0) (fun _ => 0) ≤ k * σ ^ 2 := by
        rw [witsCost_zero]
      calc M_val k σ B H cStar
          ≤ M_val k σ B H (postCode σ (fun _ => 0)) := hmin (postCode_mem_codeCube measurable_const)
        _ ≤ witsCost k σ (fun _ => 0) (fun _ => 0) :=
            M_val_postCode_le_witsCost hk hσ hB hH (admissible_zero σ) hzero_le
        _ = k * σ ^ 2 := witsCost_zero k σ
        _ ≤ witsCost k σ f g := le_of_lt hle
  · exact JStar_le_M_val hk hB0 H σ hcStar

/-- **HEADLINE EXISTENCE THEOREM (Chapter 2, Section 2.2)**:
For every `k > 0` and `σ ≥ 0`, there exists a globally optimal measurable strategy pair `(f*, g*)`
attaining the infimum `JStar k σ`. -/
theorem exists_optimal_strategy_pair {k σ : ℝ} (hk : 0 < k) (hσ : 0 ≤ σ) :
    ∃ f g : ℝ → ℝ, IsOptimal k σ f g := by
  set B : ℝ := 2 + 2 * σ
  set H : ℝ := 2 + 2 * σ + 2 * σ ^ 2
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨cStar, hcStar, hmin⟩ := exists_minimizing_code hk hB0 σ H
  refine ⟨f_min k B H cStar, g_c B H cStar, admissible_f_min_g_c hk hB0 H σ hcStar, ?_⟩
  rw [witsCost_f_min_g_c hk hB0 H σ hcStar,
      M_val_min_eq_JStar hk hσ le_rfl le_rfl hcStar hmin]

end Witsenhausen
