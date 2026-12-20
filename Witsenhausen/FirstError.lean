module
public import Witsenhausen.JointRecovery
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

/-! Quantitative mean-square error for the first action via a monotone sandwich. -/

private lemma increment_integral {F : ℝ → ℝ} (hf : Monotone F)
    {R d A : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ d)
    (hA : ∀ u, |u| ≤ R+d → |F u| ≤ A) :
    ∫ u in Icc (-R) R, F (u+d) - F (u-d) ≤ 4*A*d := by
  have hp : Monotone (fun u => F (u+d)) := hf.comp (fun _ _ h => add_le_add_left h _)
  have hm : Monotone (fun u => F (u-d)) := hf.comp (fun _ _ h => sub_le_sub_right h _)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_sub hp.intervalIntegrable hm.intervalIntegrable,
    intervalIntegral.integral_comp_add_right F d, intervalIntegral.integral_comp_sub_right F d]
  have hi (a : ℝ) : IntervalIntegrable F volume 0 a := hf.intervalIntegrable
  have h1 : (∫ u in R-d..R+d, F u) ≤ ∫ _ : ℝ in R-d..R+d, A := by
    refine intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
      intervalIntegrable_const ?_
    rintro u ⟨hu,hv⟩
    exact (abs_le.mp (hA u (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  have h2 : (∫ _ : ℝ in -R-d..-R+d, -A) ≤ ∫ u in -R-d..-R+d, F u := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hf.intervalIntegrable ?_
    rintro u ⟨hu,hv⟩
    exact (abs_le.mp (hA u (abs_le.mpr ⟨by linarith, by linarith⟩))).1
  rw [intervalIntegral.integral_const, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (hi _) (hi _)] at h1 h2
  rw [← intervalIntegral.integral_interval_sub_left (hi _) (hi _),
    ← intervalIntegral.integral_interval_sub_left (hi (R-d)) (hi (-R-d))]
  linarith only [h1,h2]

private lemma gaussian_increment {F : ℝ → ℝ} (hf : Monotone F)
    {R d A : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ d)
    (hA : ∀ u, |u| ≤ R+d → |F u| ≤ A) :
    ∫ u in Icc (-R) R, F (u+d) - F (u-d) ∂stdGauss ≤ 4*A*d := by
  have hp : Monotone (fun u => F (u+d)) := hf.comp (fun _ _ h => add_le_add_left h _)
  have hm : Monotone (fun u => F (u-d)) := hf.comp (fun _ _ h => sub_le_sub_right h _)
  have hi : IntervalIntegrable (fun u => F (u+d) - F (u-d)) volume (-R) R :=
    hp.intervalIntegrable.sub hm.intervalIntegrable
  rw [stdGauss_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top)) _ measurableSet_Icc]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul]
  apply le_trans _ (increment_integral hf hr hd hA)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  refine integral_mono_of_nonneg ?_ hi.1 ?_
  · exact ae_of_all _ fun u => mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (sub_nonneg.mpr (hf (by linarith : u-d ≤ u+d)))
  · refine ae_of_all _ fun u => mul_le_of_le_one_left
      (sub_nonneg.mpr (hf (by linarith : u-d ≤ u+d))) ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans (exp_le_one_iff.mpr (by nlinarith))
    exact inv_le_one_of_one_le₀ (Real.le_sqrt (by norm_num) (by positivity) |>.mpr
      (by linarith [pi_gt_d2]))

private lemma first_sq_majorant {x t y C T : ℝ} (he : |t| ≤ 2*|x| + C)
    (hy : |y| ≤ T) : (y-t)^2 ≤ 8*x^2 + 2*(T+C)^2 := by
  have hu : |y-t| ≤ 2*|x| + (T+C) := by linarith [abs_sub y t]
  have hi := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hi
  nlinarith only [hi, sq_nonneg (2*|x|-(T+C)), sq_abs x]

lemma first_mse_integrable {σ C T : ℝ} {f g : ℝ → ℝ} (hf : Monotone f)
    (hg : Measurable g) (henv : ∀ x, |f x| ≤ 2*|x| + C) (hgT : ∀ x, |g x| ≤ T) :
    Integrable (fun u => (g (σ*u) - f (σ*u))^2) stdGauss := by
  have hm : Measurable (fun u => (g (σ*u) - f (σ*u))^2) := by
    have hf' := hf.measurable
    fun_prop
  have hi : Integrable (fun u => 8*σ^2*u^2 + 2*(T+C)^2) stdGauss :=
    (integrable_sq_stdGauss.const_mul _).add (integrable_const _)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [mul_pow, mul_assoc] using first_sq_majorant (henv (σ*u)) (hgT (σ*u))

private lemma first_tail {σ R C : ℝ} (hr : 0 ≤ R) {f g : ℝ → ℝ}
    (henv : ∀ x, |f x| ≤ 2*|x| + C) (hout : ∀ u, R < |u| → g (σ*u) = 0) :
    (∫ u in {u : ℝ | R < |u|}, (g (σ*u) - f (σ*u))^2 ∂stdGauss) ≤
      (24*σ^2 + 4*C^2)*exp (-R^2/4) := by
  let S := {u : ℝ | R < |u|}
  have hm : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hi : IntegrableOn (fun u => 8*σ^2*u^2) S stdGauss :=
    (integrable_sq_stdGauss.const_mul _).integrableOn
  have hj : IntegrableOn (fun _ => 2*C^2) S stdGauss := (integrable_const _).integrableOn
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
    (hi.add hj) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, setIntegral_const, smul_eq_mul]
    have hp : stdGauss.real S ≤ 2 * exp (-R^2/4) := stdGauss_tail_prob_le hr
    have hq : (∫ u in S, u^2 ∂stdGauss) ≤ 3 * exp (-R^2/4) := stdGauss_tail_sq_integral_le hr
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg σ),
      mul_le_mul_of_nonneg_right hp (sq_nonneg C)]
  · filter_upwards [ae_restrict_mem hm] with u hu
    have hy : |g (σ*u)| ≤ 0 := by rw [hout u hu, abs_zero]
    simpa only [mul_pow, mul_assoc, zero_add, Pi.add_apply] using first_sq_majorant (henv (σ*u)) hy

private lemma first_central {R d A h : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ d)
    (ha : 0 ≤ A) (hh : 0 ≤ h) {F G : ℝ → ℝ} (hf : Monotone F)
    (hA : ∀ u, |u| ≤ R+d → |F u| ≤ A) (hG : ∀ u, |G u| ≤ A)
    (hsand : ∀ u, |u| ≤ R → F (u-d) - 4*h ≤ G u ∧ G u ≤ F (u+d) + 4*h) :
    (∫ u in Icc (-R) R, (G u - F u)^2 ∂stdGauss) ≤ 2*A*(4*A*d + 4*h) := by
  have hp : Monotone (fun u => F (u+d)) := hf.comp (fun _ _ h => add_le_add_left h _)
  have hm : Monotone (fun u => F (u-d)) := hf.comp (fun _ _ h => sub_le_sub_right h _)
  have hi : IntervalIntegrable (fun u => F (u+d) - F (u-d)) stdGauss (-R-1) R :=
    hp.intervalIntegrable.sub hm.intervalIntegrable
  have hj : IntegrableOn (fun u => F (u+d) - F (u-d)) (Icc (-R) R) stdGauss :=
    hi.1.mono_set (by rintro u ⟨h₁,h₂⟩; exact ⟨by linarith,h₂⟩)
  have hk : IntegrableOn (fun _ => 4*h) (Icc (-R) R) stdGauss :=
    (integrable_const _).integrableOn
  have hi' : IntegrableOn (fun u => 2*A*(F (u+d)-F (u-d)+4*h)) (Icc (-R) R) stdGauss :=
    (Integrable.add hj hk).const_mul _
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _) hi' ?_)
  · rw [integral_const_mul, integral_add hj hk]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add (gaussian_increment hf hr hd hA)
    simpa using setIntegral_le_integral (s := Icc (-R) R)
      (integrable_const (μ := stdGauss) (4*h)) (ae_of_all _ fun _ => by
        change 0 ≤ 4*h
        positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have huv := abs_le.mpr hu
    obtain ⟨hl,hr'⟩ := hsand u huv
    have h₁ : |G u-F u| ≤ 2*A := by
      linarith [abs_sub (G u) (F u), hG u, hA u (by linarith)]
    have h₂ : |G u-F u| ≤ F (u+d)-F (u-d)+4*h := by
      rw [abs_le]
      constructor <;> linarith [hf (show u-d ≤ u by linarith), hf (show u ≤ u+d by linarith)]
    rw [← sq_abs, sq]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)

/-- Quantitative first-action error from a monotone state sandwich. -/
theorem first_mse_bound {σ R h C T : ℝ} (hs : 0 < σ) (hr : 0 ≤ R)
    (hh : 0 < h) (_hc : 0 ≤ C) (ht : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Measurable g)
    (henv : ∀ x, |f x| ≤ 2*|x| + C) (hgT : ∀ x, |g x| ≤ T)
    (hout : ∀ u, R < |u| → g (σ*u) = 0)
    (hsand : ∀ x, |x| ≤ σ*R → f (x-h) - 4*h ≤ g x ∧ g x ≤ f (x+h) + 4*h) :
    let A := max T (2*(σ*R+h) + C)
    (∫ u, (g (σ*u) - f (σ*u))^2 ∂stdGauss) ≤
      2*A*(4*A*h/σ + 4*h) + (24*σ^2 + 4*C^2)*Real.exp (-R^2/4) := by
  intro A
  have hi := first_mse_integrable (σ := σ) hf hg henv hgT
  rw [← integral_add_compl (s := Icc (-R) R) measurableSet_Icc hi,
    show (Icc (-R) R)ᶜ = {u : ℝ | R < |u|} by
      ext u
      simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, ← abs_le, not_le],
    mul_div_assoc]
  apply add_le_add _ (first_tail hr henv hout)
  have ha : 0 ≤ A := ht.trans (le_max_left _ _)
  refine first_central (F := fun u => f (σ*u)) (G := fun u => g (σ*u))
    hr (by positivity) ha hh.le (hf.comp (fun _ _ huv => mul_le_mul_of_nonneg_left huv hs.le))
    ?_ (fun u => (hgT _).trans (le_max_left _ _)) ?_
  · intro u hu
    refine (henv _).trans (le_trans ?_ (le_max_right _ _))
    rw [abs_mul, abs_of_pos hs]
    have h' := mul_le_mul_of_nonneg_left hu hs.le
    rw [mul_add, mul_div_cancel₀ _ hs.ne'] at h'
    linarith
  · intro u hu
    have hx : |σ*u| ≤ σ*R := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left hu hs.le
    rw [mul_sub, mul_add, mul_div_cancel₀ _ hs.ne']
    exact hsand _ hx

end Witsenhausen

