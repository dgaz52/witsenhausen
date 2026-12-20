module
public import Witsenhausen.BenchmarkRefinement
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

/-! A two-point lower bound from overlapping Gaussian observations. -/
namespace PairBound

private lemma translate (f : ℝ → ℝ) (hf : Integrable f stdGauss) (d : ℝ) :
    Integrable (fun v => f (d+v) * gaussianPDFReal 0 1 (d+v)) ∧
    (∫ v, f (d+v) * gaussianPDFReal 0 1 (d+v)) = ∫ v, f v ∂stdGauss := by
  rw [stdGauss_eq_withDensity, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hf
  rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _),
    smul_eq_mul] at hf ⊢
  refine ⟨hf.comp_add_left d, ?_⟩
  simpa only [mul_comm] using integral_add_left_eq_self (μ := volume)
    (fun x => f x * gaussianPDFReal 0 1 x) d

private lemma pair {f g : ℝ → ℝ} (hf : Integrable f stdGauss)
    (hg : Integrable g stdGauss) (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v)
    (d e r b p : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (h : ∀ v ∈ Icc (-r) r, b ≤ f (d+v) + g (e+v) ∧
      p ≤ gaussianPDFReal 0 1 (d+v) ∧ p ≤ gaussianPDFReal 0 1 (e+v)) :
    (r+r)*(b*p) ≤ (∫ v, f v ∂stdGauss) + ∫ v, g v ∂stdGauss := by
  obtain ⟨hi, he⟩ := translate f hf d
  obtain ⟨hj, he'⟩ := translate g hg e
  rw [← he, ← he', ← integral_add hi hj]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (-r) r) (hi.add hj)
    (ae_of_all _ fun v => add_nonneg (mul_nonneg (hf0 _) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (hg0 _) (gaussianPDFReal_nonneg _ _ _))))
  have hc : IntegrableOn (fun _ : ℝ => b*p) (Icc (-r) r) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  convert setIntegral_mono_on hc (hi.add hj).integrableOn measurableSet_Icc
    (fun v hv => (mul_le_mul_of_nonneg_right (h v hv).1 hp).trans
      (by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (h v hv).2.1 (hf0 _))
          (mul_le_mul_of_nonneg_left (h v hv).2.2 (hg0 _)))) using 1
  rw [setIntegral_const, Real.volume_real_Icc, sub_neg_eq_add,
    max_eq_left (add_nonneg hr hr), smul_eq_mul]

private lemma density {x : ℝ} (h : x ^ 2 ≤ 4) : 1/25 ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div, exp_neg,
    ← mul_inv]
  have hs : √(2*π) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
  have he : exp (x^2/2) ≤ 8 := by
    refine (Real.exp_le_exp.mpr (show x^2/2 ≤ 1+1 by linarith)).trans ?_
    rw [Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact one_div_le_one_div_of_le (by positivity)
    (show √(2*π) * exp (x^2/2) ≤ 25 from
      (mul_le_mul hs he (exp_pos _).le (by norm_num)).trans (by norm_num)) |>.trans_eq
      (by rw [one_div])

private lemma riskInt {B H : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : c ∈ CodeCube) (t : ℝ) :
    Integrable (fun v => (t - g_c B H c (t + v)) ^ 2) stdGauss := by
  have hcont : Continuous (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) :=
    (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
  have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
    (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact risk_integrand_le_majorant hB (abs_nonneg t) H c le_rfl v

theorem conditional {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    (x t s : ℝ) :
    1/50 ≤ Q_c (1/25) B H c x t + Q_c (1/25) B H c (x+2) s := by
  unfold Q_c condLoss
  have hw := sq_nonneg ((t-x)+(s-(x+2)))
  have ht := R_c_nonneg B H c t
  have hs := R_c_nonneg B H c s
  by_cases h : (s-t-2)^2 ≥ 1
  · nlinarith
  have hlo : 1 ≤ s-t := by nlinarith
  have hhi : s-t ≤ 3 := by nlinarith
  have hr : 1/50 ≤ R_c B H c t + R_c B H c s := by
    unfold R_c
    refine le_trans (by norm_num : (1:ℝ)/50 ≤ (1/2+1/2)*(1/2*(1/25)))
      (pair (riskInt hB hc t) (riskInt hB hc s) (fun _ => sq_nonneg _)
        (fun _ => sq_nonneg _) ((s-t)/2) ((t-s)/2) _ _ _ (by norm_num) (by norm_num) ?_)
    rintro v ⟨hv,hv'⟩
    refine ⟨?_, density ?_, density ?_⟩
    · rw [show s + ((t-s)/2 + v) = t + ((s-t)/2 + v) by ring]
      nlinarith only [sq_nonneg (s+t-2*g_c B H c (t + ((s-t)/2 + v))),
        show 1 ≤ (s-t)^2 by nlinarith]
    · nlinarith only [mul_nonneg (show 0 ≤ 2 - ((s-t)/2 + v) by linarith)
        (show 0 ≤ 2 + ((s-t)/2 + v) by linarith)]
    · nlinarith only [mul_nonneg (show 0 ≤ 2 - ((t-s)/2 + v) by linarith)
        (show 0 ≤ 2 + ((t-s)/2 + v) by linarith)]
  nlinarith [sq_nonneg (t-x), sq_nonneg (s-(x+2))]

private lemma densitySmall {x : ℝ} (ha : -1 ≤ x) (hb : x ≤ 1) :
    1/5 ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div, exp_neg,
    ← mul_inv]
  have hs : √(2*π) ≤ 13/5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
  have he : exp (x^2/2) ≤ 17/10 := by
    have hm : exp (x^2/2) * exp (x^2/2) ≤ exp 1 := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by nlinarith)
    nlinarith [exp_one_lt_d9]
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul hs he (exp_pos _).le (by norm_num)).trans (by norm_num))

/-- A uniform positive lower bound for the classical control problem. -/
theorem benchmark_lower : 2/625 ≤ controlMinCost (1/25) 5 := by
  have hk : 0 < (1:ℝ)/25 := by norm_num
  have hB : (0:ℝ) ≤ 12 := by norm_num
  obtain ⟨c,hc,hmin⟩ := exists_minimizing_code hk hB 5 62
  rw [controlMinCost_eq_JStar, ← M_val_min_eq_JStar hk (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (2:ℝ) + 2*5 ≤ 12) (by norm_num : (2:ℝ)+2*5+2*5^2 ≤ 62) hc hmin]
  have hi := integrable_m_c_stdGauss hk hB 5 62 hc
  have hn := fun v : ℝ => m_c_nonneg hk.le 12 62 c (5*v)
  have h := pair hi hi hn hn (-1/5) (1/5) (4/5) (1/50) (1/5)
    (by norm_num) (by norm_num)
  unfold M_val
  suffices hh : ∀ v ∈ Icc (-(4/5:ℝ)) (4/5),
      1/50 ≤ m_c (1/25) 12 62 c (5*(-1/5+v)) + m_c (1/25) 12 62 c (5*(1/5+v)) ∧
      1/5 ≤ gaussianPDFReal 0 1 (-1/5+v) ∧ 1/5 ≤ gaussianPDFReal 0 1 (1/5+v) by
    linarith only [h hh]
  rintro v ⟨hv,hv'⟩
  refine ⟨?_, densitySmall (by linarith) (by linarith), densitySmall (by linarith) (by linarith)⟩
  rw [show 5*(1/5+v) = 5*(-1/5+v)+2 by ring,
    ← Q_c_f_min_eq_m_c hk hB 62 hc, ← Q_c_f_min_eq_m_c hk hB 62 hc]
  exact conditional hB 62 hc _ _ _

end PairBound
end Witsenhausen

