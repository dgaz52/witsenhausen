module

public import Witsenhausen.AllOptimalControls

@[expose] public section

/-!
# Strict ordering of optimal estimates

A linear competitor excludes constant first states. Gaussian likelihoods
at two ordered observations cross exactly once after rescaling at the lower
posterior mean. Integrating the resulting strict comparison proves that the
continuous representative of every optimal estimate is strictly increasing.
-/

open MeasureTheory Filter Real
namespace Witsenhausen

theorem optimal_state_nonconstant {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {f g : ℝ → ℝ} (ha : Admissible σ f g) (ho : witsCost k σ f g = JStar k σ)
    (d : ℝ) : ¬ ∀ᵐ u ∂stdGauss, f (σ*u) = d := by
  intro he
  have h : firstCharge σ f = d^2 + σ^2 := by
    rw [← firstCharge_const]
    unfold firstCharge
    apply integral_congr_ae
    filter_upwards [he] with u hu
    rw [hu]
  have hl := JStar_le_witsCost hk.le (admissible_linear σ (k/(1+k)) 0)
  rw [witsCost_linear] at hl
  rw [witsCost_eq_charges ha,h] at ho
  have hl' : JStar k σ ≤ k * σ^2 / (1+k) := by
    refine hl.trans_eq ?_
    have : 0 < 1+k := by positivity
    field_simp
    ring
  have ht : k * σ^2 / (1+k) < k * σ^2 :=
    div_lt_self (by positivity) (by linarith)
  nlinarith [secondCharge_nonneg σ f g, mul_nonneg hk.le (sq_nonneg d)]

private theorem positive_integral {F : ℝ → ℝ} (hi : Integrable F stdGauss)
    (hn : ∀ u, 0 ≤ F u) (hne : ¬ ∀ᵐ u ∂stdGauss, F u = 0) :
    0 < ∫ u, F u ∂stdGauss := by
  exact lt_of_le_of_ne (integral_nonneg hn) fun he =>
    hne ((integral_eq_zero_iff_of_nonneg hn hi).mp he.symm)

private theorem ratio_strict {F : ℝ → ℝ} (hm : Measurable F)
    (hi : Integrable F stdGauss) (hn : ∀ d, ¬ ∀ᵐ u ∂stdGauss, F u = d) :
    StrictMono (fun y : ℝ =>
      (∫ u, F u * exp (y * F u - (F u)^2/2) ∂stdGauss) /
      (∫ u, exp (y * F u - (F u)^2/2) ∂stdGauss)) := by
  let w := fun y u => exp (y * F u - (F u)^2/2)
  let D := fun y => ∫ u, w y u ∂stdGauss
  let N := fun y => ∫ u, F u * w y u ∂stdGauss
  have hw (y : ℝ) : Integrable (w y) stdGauss := by
    refine (integrable_const (exp (y^2/2))).mono' (by unfold w; fun_prop) ?_
    filter_upwards with u
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_mul_sub_sq_le y (F u)
  have hp (y : ℝ) : 0 < D y := by
    apply positive_integral (hw y) (fun u => (exp_pos _).le)
    intro he
    obtain ⟨u,hu⟩ := he.exists
    exact (exp_pos _).ne' hu
  have hf (y : ℝ) : Integrable (fun u => F u * w y u) stdGauss := by
    refine (hi.norm.mul_const (exp (y^2/2))).mono' (by unfold w; fun_prop) ?_
    filter_upwards with u
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_sub_sq_le y (F u)) (norm_nonneg _)
  intro y z hyz
  change N y / D y < N z / D z
  let m := N y / D y
  let C := exp ((z-y)*m)
  let A := fun t u => F u * w t u - m * w t u
  have ha (t : ℝ) : Integrable (A t) stdGauss := (hf t).sub ((hw t).const_mul m)
  have he (t : ℝ) : (∫ u, A t u ∂stdGauss) = N t - m * D t := by
    unfold A
    rw [integral_sub (hf t) ((hw t).const_mul m), integral_const_mul]
  let R := fun u => A z u - C * A y u
  have hr (u : ℝ) (hu : F u ≠ m) : 0 < R u := by
    have eq : R u = (F u - m) * (w z u - C * w y u) := by unfold R A; ring
    rw [eq]
    unfold w C
    rw [← exp_add]
    rcases lt_or_gt_of_ne hu with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (exp_lt_exp.mpr (by nlinarith [mul_pos (sub_pos.mpr hyz) (sub_pos.mpr h)])))
    · exact mul_pos (sub_pos.mpr h)
        (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith [mul_pos (sub_pos.mpr hyz) (sub_pos.mpr h)])))
  have hrn (u : ℝ) : 0 ≤ R u := by
    by_cases h : F u = m
    · simp [R,A,h]
    exact (hr u h).le
  have hrp : 0 < ∫ u, R u ∂stdGauss := by
    refine positive_integral ((ha z).sub ((ha y).const_mul C)) hrn ?_
    intro h
    apply hn m
    filter_upwards [h] with u hu
    exact by_contra fun hne => (hr u hne).ne' hu
  unfold R at hrp
  rw [integral_sub (ha z) ((ha y).const_mul C), integral_const_mul, he, he,
    show m * D y = N y from div_mul_cancel₀ _ (hp y).ne'] at hrp
  apply (lt_div_iff₀ (hp z)).mpr
  change m * D z < N z
  linarith

/-- The posterior mean of every optimal state is strictly increasing. -/
theorem optimal_posterior_strictMono {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {f g : ℝ → ℝ} (ha : Admissible σ f g) (ho : witsCost k σ f g = JStar k σ) :
    StrictMono (g_c (BParam σ) (HParam σ) (postCode σ f)) := by
  have hm : Measurable (fun u : ℝ => f (σ*u)) := ha.1.comp (measurable_const.mul measurable_id)
  have hi : Integrable (fun u => f (σ*u)^2) stdGauss := by
    have hr : Integrable (fun u : ℝ => 2 * (f (σ*u) - σ*u)^2 + 2 * (σ^2 * u^2)) stdGauss :=
      (ha.2.2.1.const_mul 2).add ((integrable_sq_stdGauss.const_mul (σ^2)).const_mul 2)
    refine hr.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f (σ*u) - 2*(σ*u))]
  have hf := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hb := second_moment_bound_of_le_zero hk ha (ho.le.trans (JStar_le_zero_cost hk.le))
  have he := g_c_postCode_eq_ratio hs.le (BParam_ge σ) (HParam_ge σ) ha.1 hi hb
  intro y z hyz
  rw [he, he, A_c_deriv_postCode_eq ha.1, A_c_deriv_postCode_eq ha.1,
    A_c_postCode_eq ha.1, A_c_postCode_eq ha.1]
  exact ratio_strict hm hf (optimal_state_nonconstant hk hs ha ho) hyz

/-- Every optimal decoder is Lebesgue almost everywhere equal to a continuous,
strictly increasing decoder attaining the same global minimum. -/
theorem optimal_decoder_strict_representative {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {f g : ℝ → ℝ} (ha : Admissible σ f g) (ho : witsCost k σ f g = JStar k σ) :
    ∃ h : ℝ → ℝ, g =ᵐ[volume] h ∧ Continuous h ∧ StrictMono h ∧
      Admissible σ f h ∧ witsCost k σ f h = JStar k σ := by
  obtain ⟨_,hp,hc,_⟩ := optimal_posterior_representation hk hs (BParam_ge σ) (HParam_ge σ) ha ho
  exact ⟨_, (observation_ae_iff ha.1 ha.2.1 hp.2.1 σ).mp (optimal_decoder_ae_eq hk ha hp ho hc),
    continuous_g_c_in_y _ _ (postCode_mem_codeCube ha.1),
    optimal_posterior_strictMono hk hs ha ho, hp, hc⟩

/-- In additive control notation the second action has the opposite sign. -/
theorem optimal_second_action_strict_representative {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ c : ℝ → ℝ, b =ᵐ[volume] c ∧ Continuous c ∧ StrictAnti c ∧
      controlAdmissible σ a c ∧ controlCost k σ a c = controlMinCost k σ := by
  rw [controlCost_eq_witsCost, controlMinCost_eq_JStar] at ho
  obtain ⟨h,he,hc,hm,ha',ho'⟩ :=
    optimal_decoder_strict_representative hk hs ((controlAdmissible_iff _ _ _).mp ha) ho
  refine ⟨fun y => -h y, ?_, hc.neg, fun _ _ hxy => neg_lt_neg (hm hxy), ?_, ?_⟩
  · filter_upwards [he] with y hy
    simpa only [neg_neg] using congrArg Neg.neg hy
  · rw [controlAdmissible_iff]
    simpa only [neg_neg] using ha'
  · rw [controlCost_eq_witsCost, controlMinCost_eq_JStar]
    simpa only [neg_neg] using ho'

/-- Every stream passing every solver test yields a strictly increasing estimate
at all real observations, including those in exceptional null sets. -/
theorem passing_decoder_strictMono {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {s : ℕ → Bool} (hp : ∀ p, stageTest k σ p s) :
    StrictMono (g_c (BParam σ) (HParam σ) (stringToCode s)) := by
  have hc := stringToCode_mem_codeCube s
  have ha := admissible_f_min_g_c hk (BParam_nonneg σ) (HParam σ) σ hc
  have ho := (all_optimal_pairs hk hs ha).mpr
    ⟨s,hp,Eventually.of_forall fun _ => rfl,EventuallyEq.rfl⟩
  obtain ⟨h,he,hcont,hmono,_⟩ := optimal_decoder_strict_representative hk hs ha ho
  rw [Measure.eq_of_ae_eq he (continuous_g_c_in_y _ _ hc) hcont]
  exact hmono

end Witsenhausen
