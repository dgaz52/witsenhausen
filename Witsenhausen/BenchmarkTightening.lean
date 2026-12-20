module
public import Witsenhausen.BenchmarkAdvance
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace GaussianOverlap

/-! Compare both shifted densities with a common narrower Gaussian. -/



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


private lemma overlap (x a z v : ℝ) (h : z - (a*v)^2/2 ≤ -(x+v)^2/2) :
    exp z * gaussianPDFReal 0 1 (a*v) ≤ gaussianPDFReal 0 1 (x+v) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

theorem paired {f g : ℝ → ℝ} (hf : Integrable f stdGauss)
    (hg : Integrable g stdGauss) (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v)
    (d e a b z : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ v, b ≤ f (d+v) + g (e+v))
    (hd : ∀ v, z - (a*v)^2/2 ≤ -(d+v)^2/2)
    (he : ∀ v, z - (a*v)^2/2 ≤ -(e+v)^2/2) :
    b * exp z * a⁻¹ ≤ (∫ v, f v ∂stdGauss) + ∫ v, g v ∂stdGauss := by
  obtain ⟨hi, ht⟩ := translate f hf d
  obtain ⟨hj, hu⟩ := translate g hg e
  rw [← ht, ← hu, ← integral_add hi hj]
  calc
    _ = ∫ v, b * exp z * gaussianPDFReal 0 1 (a*v) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (gaussianPDFReal 0 1) a,
        integral_gaussianPDFReal_eq_one _ one_ne_zero, abs_of_pos (inv_pos.mpr ha),
        smul_eq_mul, mul_one]
    _ ≤ _ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg
        (mul_nonneg hb (exp_pos _).le) (gaussianPDFReal_nonneg _ _ _)) (hi.add hj) ?_
      filter_upwards with v
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_right (h v) (mul_nonneg (exp_pos _).le
        (gaussianPDFReal_nonneg _ _ _))).trans ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (overlap d a z v (hd v)) (hf0 _))
        (mul_le_mul_of_nonneg_left (overlap e a z v (he v)) (hg0 _))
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


theorem risk {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    (t s : ℝ) :
    (s-t)^2/2 * exp (-9*(s-t)^2/64) * 3⁻¹ ≤ R_c B H c t + R_c B H c s := by
  refine paired (riskInt hB hc t) (riskInt hB hc s) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) ((s-t)/2) ((t-s)/2) _ _ _ (by norm_num) (by positivity) ?_ ?_ ?_
  · intro v
    rw [show s + ((t-s)/2 + v) = t + ((s-t)/2 + v) by ring]
    nlinarith only [sq_nonneg (s+t-2*g_c B H c (t + ((s-t)/2 + v)))]
  · intro v
    nlinarith only [sq_nonneg (16*v-(s-t))]
  · intro v
    nlinarith only [sq_nonneg (16*v+(s-t))]

private lemma segment {D : ℝ} (hD : 0 ≤ D) (u q : ℝ) (n : ℕ) (hu : D ≤ u)
    (hq : 0 ≤ q) (ht : q * (2.72:ℝ)^n ≤ n - 9*u^2/64 + 1)
    (hm : 3/20 ≤ (D-3)^2/50 + D^2/2*q*3⁻¹) :
    3/20 ≤ (D-3)^2/50 + D^2/2*exp (-9*D^2/64)*3⁻¹ := by
  have hn : exp (n : ℝ) ≤ (2.72:ℝ)^n := by
    rw [← mul_one (n : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have hq' : q ≤ exp (-9*D^2/64) := by
    apply le_of_mul_le_mul_right _ (exp_pos (n:ℝ))
    rw [← exp_add]
    exact (mul_le_mul_of_nonneg_left hn hq).trans (ht.trans
      (le_trans (by nlinarith) (add_one_le_exp _)))
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq' (by positivity)) (by positivity)))

private lemma numerical (D : ℝ) :
    3/20 ≤ (D-3)^2/50 + D^2/2*exp (-9*D^2/64)*3⁻¹ := by
  have hx : 0 ≤ D^2/2*exp (-9*D^2/64)*3⁻¹ := by positivity
  by_cases hD : 0 ≤ D
  · by_cases h1 : D ≤ 1.6
    · exact segment hD 1.6 0.6 0 h1 (by norm_num) (by norm_num)
        (by nlinarith only [sq_nonneg (D-1/2)])
    by_cases h2 : D ≤ 3
    · exact segment hD 3 0.269 1 h2 (by norm_num) (by norm_num)
        (by nlinarith only [h1, sq_nonneg (D-1.6)])
    by_cases h3 : D ≤ 3.9
    · exact segment hD 3.9 0.116 2 h3 (by norm_num) (by norm_num)
        (by nlinarith only [h2, sq_nonneg (D-3)])
    by_cases h4 : D ≤ 4.5
    · exact segment hD 4.5 0.057 3 h4 (by norm_num) (by norm_num)
        (by nlinarith only [h3, sq_nonneg (D-3.9)])
    by_cases h5 : D ≤ 4.85
    · exact segment hD 4.85 0.034 3 h5 (by norm_num) (by norm_num)
        (by nlinarith only [h4, sq_nonneg (D-4.5)])
    by_cases h6 : D ≤ 5.2
    · exact segment hD 5.2 0.0218 4 h6 (by norm_num) (by norm_num)
        (by nlinarith only [h5, sq_nonneg (D-4.85)])
    by_cases h7 : D ≤ 5.55
    · exact segment hD 5.55 0.0122 4 h7 (by norm_num) (by norm_num)
        (by nlinarith only [h6, sq_nonneg (D-5.2)])
    by_cases h8 : D ≤ 5.8
    · exact segment hD 5.8 0.0085 5 h8 (by norm_num) (by norm_num)
        (by nlinarith only [h7, sq_nonneg (D-5.55)])
    nlinarith only [h8, hx, sq_nonneg (D-5.8)]
  · nlinarith only [hD, hx, sq_nonneg D]

theorem conditional {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    (x t s : ℝ) :
    3/20 ≤ Q_c (1/25) B H c x t + Q_c (1/25) B H c (x+3) s := by
  unfold Q_c condLoss
  nlinarith only [sq_nonneg ((t-x)+(s-(x+3))), risk hB H hc t s, numerical (s-t)]

/-- Full-line Gaussian comparison for the classical benchmark. -/
theorem benchmark_lower : 17/320 ≤ controlMinCost (1/25) 5 := by
  have hk : 0 < (1:ℝ)/25 := by norm_num
  have hB : (0:ℝ) ≤ 12 := by norm_num
  obtain ⟨c,hc,hmin⟩ := exists_minimizing_code hk hB 5 62
  rw [controlMinCost_eq_JStar, ← M_val_min_eq_JStar hk (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (2:ℝ) + 2*5 ≤ 12) (by norm_num : (2:ℝ)+2*5+2*5^2 ≤ 62) hc hmin]
  have hi := integrable_m_c_stdGauss hk hB 5 62 hc
  have hn := fun v : ℝ => m_c_nonneg hk.le 12 62 c (5*v)
  have hp : ∀ v : ℝ, 3/20 ≤ m_c (1/25) 12 62 c (5*(-3/10+v)) +
      m_c (1/25) 12 62 c (5*(3/10+v)) := by
    intro v
    rw [show 5*(3/10+v) = 5*(-3/10+v)+3 by ring,
      ← Q_c_f_min_eq_m_c hk hB 62 hc, ← Q_c_f_min_eq_m_c hk hB 62 hc]
    exact conditional hB 62 hc _ _ _
  have h := paired hi hi hn hn (-3/10) (3/10) (6/5) (3/20) (-3/20)
    (by norm_num) (by norm_num) hp
    (by intro v; nlinarith only [sq_nonneg (22*v+15)])
    (by intro v; nlinarith only [sq_nonneg (22*v-15)])
  unfold M_val
  linarith only [h, add_one_le_exp (-3/20)]

end GaussianOverlap
end Witsenhausen

