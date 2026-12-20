module
public import Witsenhausen.BenchmarkTightening
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

/-! Tail budget for the compactly supported benchmark policy. -/

private noncomputable def major (u : ℝ) : ℝ :=
  (2/5*1664) * exp (415/13) * (Iic (-8:ℝ)).indicator (fun v : ℝ => exp (831/104*v)) u

private lemma major_int : Integrable major := by
  exact ((integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 831/104) (-8))).const_mul _

private lemma major_nonneg (u : ℝ) : 0 ≤ major u := by
  unfold major Set.indicator
  split <;> positivity

private lemma major_eval : ∫ u, major u = 2/5*1664/(831/104) / exp 32 := by
  unfold major
  rw [integral_const_mul, integral_indicator measurableSet_Iic,
    integral_exp_mul_Iic (by norm_num : (0:ℝ) < 831/104),
    show (831/104:ℝ)*(-8) = -(415/13+32) by norm_num, exp_neg, exp_add]
  field_simp <;> ring

private lemma major_pointwise {u : ℝ} (hu : 8 ≤ u) :
    gaussianPDFReal 0 1 u * (u^2+1600) ≤ major (-u) := by
  have hpi : (√(2*π))⁻¹ ≤ 2/5 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : (5/2:ℝ) ≤ √(2*π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_d2]
    linarith
  have hq : u^2 + 1600 ≤ 1664 * exp (u^2/2 - 831/104*u + 415/13) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num))
    nlinarith [sq_nonneg (u-8)]
  unfold gaussianPDFReal major
  simp only [NNReal.coe_one, mul_one, sub_zero, Set.indicator_of_mem
    (show -u ∈ Iic (-8:ℝ) from neg_le_neg hu)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hpi (exp_pos _).le) hq
    (by positivity) (by positivity))
  rw [show ∀ a b c d : ℝ, a*b*(c*d) = a*c*(b*d) by intros; ring, ← exp_add,
    mul_assoc (2/5*1664), ← exp_add]
  exact le_of_eq (by congr 2; ring)

theorem source_tail_refined :
    (∫ u in {u : ℝ | 8 < |u|}, u^2 + 1600 ∂stdGauss) ≤ 211/10^14 := by
  let S := {u : ℝ | 8 < |u|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  rw [stdGauss_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top) _ hS]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul]
  have hi : Integrable (fun u => major u + major (-u)) := major_int.add major_int.comp_neg
  apply le_trans _ (le_trans (setIntegral_le_integral (s := S) hi
    (ae_of_all _ fun u => add_nonneg (major_nonneg u) (major_nonneg (-u)))) ?_)
  · refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
    · exact ae_of_all _ fun u => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)
    · filter_upwards [ae_restrict_mem hS] with u hu
      rcases lt_abs.mp (show 8 < |u| from hu) with h|h
      · exact le_add_of_nonneg_of_le (major_nonneg _) (major_pointwise h.le)
      · have he := major_pointwise (u := -u) (by linarith)
        rw [neg_neg, neg_sq, show gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u by
          simp [gaussianPDFReal]] at he
        exact le_add_of_le_of_nonneg he (major_nonneg _)
  · have he : (78962:ℝ)*10^9 ≤ exp 32 := by
      rw [show (32:ℝ) = (32:ℕ)*1 by norm_num, exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 32)
    rw [integral_add major_int major_int.comp_neg, integral_neg_eq_self, major_eval]
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2/5*1664/(831/104))
      (by norm_num) he
    linarith only [h]

theorem source_tail :
    (∫ u in {u : ℝ | 8 < |u|}, u^2 + 1600 ∂stdGauss) ≤ 3/10^12 :=
  source_tail_refined.trans (by norm_num)

theorem noise_tail :
    6400 * stdGauss.real {v : ℝ | 9 < |v|} ≤ 1/10^13 := by
  have he : (2:ℝ)*10^17 ≤ exp (9^2/2) := by
    refine le_trans ?_ (exp_le_exp.mpr (by norm_num : (40:ℝ) ≤ 9^2/2))
    rw [show (40:ℝ) = (40:ℕ)*1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 40)
  have h := stdGauss_tail_prob_le_sharp (by norm_num : (0:ℝ) ≤ 9)
  rw [neg_div, exp_neg, ← one_div] at h
  unfold Measure.real
  linarith only [h, one_div_le_one_div_of_le (by norm_num) he]

end UpperCertificate
end Witsenhausen
