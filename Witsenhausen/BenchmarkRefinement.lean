module
public import Witsenhausen.BenchmarkBounds
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

/-!
# A seven-unit shifted lattice for the Gaussian benchmark

A tangent exponential bounds the full Gaussian-weighted squared decoding
error, including jumps over more than one cell. The bound on the first
cost comes from averaging the shift over 64 equally spaced phases.
-/

open MeasureTheory ProbabilityTheory Real Set

namespace Witsenhausen.Lattice.Seven

noncomputable def envelope (v : ℝ) :=
  2/5 * exp (49/8) * (Iic (-(7/2:ℝ))).indicator (fun u : ℝ => exp (7/2*u)) v

lemma envelope_nonneg (v : ℝ) : 0 ≤ envelope v := by
  unfold envelope Set.indicator
  split <;> positivity

lemma envelope_int : Integrable envelope := by
  exact ((integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<7/2) (-(7/2:ℝ)))).const_mul _

lemma envelope_eval : ∫ v, envelope v = 4/35 / exp (49/8) := by
  unfold envelope
  rw [integral_const_mul, integral_indicator measurableSet_Iic,
    integral_exp_mul_Iic (by norm_num : (0:ℝ)<7/2)]
  rw [show (7/2:ℝ)*-(7/2) = -(49/8 + 49/8) by ring, exp_neg, exp_add]
  field_simp
  ring

lemma tail (v : ℝ) (n : ℤ) (hn : 1 ≤ n) (hv : 7*((n:ℝ)-1/2) ≤ v) :
    (n:ℝ)^2 * gaussianPDFReal 0 1 v ≤ envelope (-v) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : (n:ℝ) ≤ exp ((v - 7/2)^2 / 4) := by
    apply le_trans _ (add_one_le_exp _)
    by_cases he : n = 1
    · rw [he]; push_cast; nlinarith [sq_nonneg (v-7/2)]
    · have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [sq_nonneg (v-7/2-2)]
  have h2 : (n:ℝ)^2 ≤ exp ((v-7/2)^2 / 2) := by
    convert pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ n) h1 2 using 1
    rw [sq (exp _), ← exp_add]
    congr 1
    ring
  have hpi : (√(2*π))⁻¹ ≤ 2/5 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : (5/2:ℝ) ≤ √(2*π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_d2]
    linarith
  unfold gaussianPDFReal envelope
  simp only [NNReal.coe_one, mul_one, sub_zero, Set.indicator_of_mem (show -v ∈ Iic (-(7/2:ℝ)) by
    change -v ≤ _; linarith)]
  apply le_trans (mul_le_mul h2 (mul_le_mul_of_nonneg_right hpi (exp_pos _).le)
    (by positivity) (exp_pos _).le)
  rw [show ∀ a b : ℝ, a * (2/5 * b) = 2/5 * (a*b) by intros; ring, mul_assoc,
    ← exp_add, ← exp_add]
  exact le_of_eq (by congr 2; ring)

noncomputable def noise7 (v : ℝ) := (⌊v/7+1/2⌋ : ℝ)^2

lemma weight_le (v : ℝ) :
    noise7 v * (gaussianPDF 0 1 v).toReal ≤ envelope v + envelope (-v) := by
  rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 v)]
  let n := ⌊v/7+1/2⌋
  have h1 : (n:ℝ) ≤ v/7+1/2 := Int.floor_le _
  have h2 : v/7+1/2 < (n:ℝ)+1 := Int.lt_floor_add_one _
  change (n:ℝ)^2 * _ ≤ _
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have h := tail (-v) (-n) (by omega) (by push_cast; linarith)
    rw [Int.cast_neg, neg_sq, neg_neg,
      show gaussianPDFReal 0 1 (-v) = gaussianPDFReal 0 1 v by simp [gaussianPDFReal]] at h
    exact le_add_of_le_of_nonneg h (envelope_nonneg _)
  · rw [hn]; norm_num; exact add_nonneg (envelope_nonneg _) (envelope_nonneg _)
  · exact le_add_of_nonneg_of_le (envelope_nonneg _) (tail v n (by omega) (by linarith))

lemma noise7_int : Integrable noise7 stdGauss := by
  rw [stdGauss_eq_withDensity, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun z => gaussianPDF_lt_top))]
  apply (envelope_int.add envelope_int.comp_neg).mono'
  · exact ((show Measurable noise7 by unfold noise7; fun_prop).mul
      (measurable_gaussianPDF 0 1).ennreal_toReal).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold noise7; positivity)]
    exact weight_le v

lemma noise7_avg : (∫ v, noise7 v ∂stdGauss) ≤ 8/35 / exp (49/8) := by
  rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun z => gaussianPDF_lt_top))]
  apply le_trans (integral_mono_of_nonneg _ (envelope_int.add envelope_int.comp_neg) _)
  · change (∫ v, envelope v + envelope (-v)) ≤ _
    rw [integral_add envelope_int envelope_int.comp_neg, integral_neg_eq_self, envelope_eval]
    exact le_of_eq (by ring)
  · filter_upwards with v
    simp only [Pi.zero_apply,smul_eq_mul]; unfold noise7; positivity
  · filter_upwards with v
    rw [smul_eq_mul, mul_comm]
    exact weight_le v
noncomputable def quant (t x : ℝ) : ℝ := 7 * (⌊x/7+t⌋ + 1/2 - t : ℝ)

lemma mq (t : ℝ) : Measurable (quant t) := by
  unfold quant
  fun_prop

lemma second (t x v : ℝ) :
    (quant t x - quant t (quant t x + v))^2 = 49 * noise7 v := by
  unfold quant noise7
  rw [show (7 * (⌊x/7+t⌋ + 1/2 - t : ℝ) + v)/7+t =
    v/7+1/2+(⌊x/7+t⌋:ℝ) by ring, Int.floor_add_intCast]
  push_cast
  ring

lemma pointwise (k σ t : ℝ) (hk : 0 ≤ k) :
    JStar k σ ≤ k * (49 * M (σ/7) t) + (56/5) / exp (49/8) := by
  have h1 : (fun u : ℝ => (quant t (σ*u) - σ*u)^2) =
      fun u => 49 * err (σ/7*u+t) := by
    funext u
    unfold quant err Int.fract
    rw [show σ/7*u+t = σ*u/7+t by ring]
    ring
  have h2 : (fun p : ℝ × ℝ => (quant t (σ*p.1) - quant t (quant t (σ*p.1) + p.2))^2) =
      fun p => 49 * noise7 p.2 := by
    funext p
    exact second _ _ _
  have ha : Admissible σ (quant t) (quant t) := by
    refine ⟨mq t, mq t, ?_, ?_⟩
    · rw [h1]; exact (int_err _ _).const_mul _
    · rw [h2]; exact (noise7_int.comp_snd stdGauss).const_mul _
  apply (JStar_le_witsCost hk ha).trans
  rw [witsCost_eq_charges ha]
  unfold firstCharge secondCharge stdGaussProd M
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_prod _ (noise7_int.comp_snd stdGauss)]
  simp only [integral_const, probReal_univ, one_smul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left noise7_avg (by norm_num : (0:ℝ) ≤ 49)).trans (by rw [← mul_div_assoc]; norm_num)

/-- A uniform upper bound independent of the source standard deviation. -/
theorem dyadic_bound (k σ : ℝ) (hk : 0 ≤ k) :
    JStar k σ ≤ k * (49 * 683 / 8192) + (56/5) / exp (49/8) := by
  have h0 : ∀ t, JStar k σ ≤ (49*k) * M (σ/7) t + (56/5) / exp (49/8) := by
    intro t
    linarith only [pointwise k σ t hk]
  have h1 := refine_phase _ _ _ _ h0
  have h2 := refine_phase _ _ _ _ h1
  have h3 := refine_phase _ _ _ _ h2
  have h4 := refine_phase _ _ _ _ h3
  have h5 := refine_phase _ _ _ _ h4
  have h6 := refine_phase _ _ _ _ h5
  have h7 := h6 0
  have hu (a : ℝ) : M a 0 ≤ 1/4 := by
    simpa [M] using integral_mono (int_err a 0) (integrable_const (μ := stdGauss) (1/4:ℝ))
      (fun u => err_le _)
  linarith only [h7, mul_le_mul_of_nonneg_left (hu (2*(2*(2*(2*(2*(2*(σ/7)))))))) hk, hk]

lemma exp_lower : (456:ℝ) < exp (49/8) := by
  have h : (1/128:ℝ) + 1 ≤ exp (1/128) := Real.add_one_le_exp _
  rw [show (49/8:ℝ) = (6:ℕ)*1+(16:ℕ)*(1/128) by norm_num, exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul]
  have h6 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  have h16 := pow_le_pow_left₀ (by norm_num) h 16
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul h6 h16 (by positivity) (by positivity))

/-- Uniform in the standard deviation. In particular the benchmark cost is below 0.188. -/
theorem bound_at_weight (σ : ℝ) : controlMinCost (1/25) σ < 188/1000 := by
  rw [controlMinCost_eq_JStar]
  apply lt_of_le_of_lt (dyadic_bound _ _ (by norm_num))
  have e := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 56/5)
    (by norm_num : (0:ℝ) < 456) exp_lower.le
  linarith

theorem benchmark_bound : controlMinCost (1/25) 5 < 188/1000 := bound_at_weight _

theorem benchmark_linear_gap (a c : ℝ) :
    controlMinCost (1/25) 5 + 772/1000 <
      witsCost (1/25) 5 (fun x => a*x) (fun y => c*y) := by
  have h := (linear_optimum (show (2:ℝ) ≤ 5 by norm_num)).2
    (show witsCost (1/(5:ℝ)^2) 5 (fun x => a*x) (fun y => c*y) ∈ _ from ⟨a,c,rfl⟩)
  norm_num at h
  linarith [benchmark_bound]

end Witsenhausen.Lattice.Seven
