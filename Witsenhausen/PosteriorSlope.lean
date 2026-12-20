module

public import Witsenhausen.OptimalVariation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Quantitative regularity of optimal estimates

The derivative of the posterior mean is the posterior variance. It is
bounded by the posterior second moment around the observation, which in
turn is bounded by the unweighted second moment around that same point.
-/

open MeasureTheory Filter Real Topology
namespace Witsenhausen
noncomputable section

private def tilt (F : ℝ → ℝ) (y u : ℝ) := exp (y * F u - (F u)^2/2)

private theorem tilt_deriv {F G : ℝ → ℝ} (hm : Measurable F) (hg : Measurable G)
    (hi : Integrable G stdGauss) (hj : Integrable (fun u => G u * F u) stdGauss) (y : ℝ) :
    Integrable (fun u => G u * tilt F y u) stdGauss ∧
    Integrable (fun u => G u * F u * tilt F y u) stdGauss ∧
    HasDerivAt (fun t => ∫ u, G u * tilt F t u ∂stdGauss)
      (∫ u, G u * F u * tilt F y u ∂stdGauss) y := by
  let T := |y|+1
  have hn : {t : ℝ | |t| < T} ∈ 𝓝 y :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (show |y| < T by unfold T; linarith)
  have hb (u t : ℝ) (ht : |t| ≤ T) : ‖tilt F t u‖ ≤ exp (T^2/2) := by
    unfold tilt
    rw [norm_of_nonneg (exp_pos _).le]
    apply (exp_mul_sub_sq_le t (F u)).trans
    exact exp_le_exp.mpr (by nlinarith [sq_abs t, pow_le_pow_left₀ (abs_nonneg t) ht 2])
  have hi' : Integrable (fun u => G u * tilt F y u) stdGauss := by
    refine (hi.norm.mul_const (exp (T^2/2))).mono' (by unfold tilt; fun_prop) ?_
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb u y (by unfold T; linarith)) (norm_nonneg _)
  refine ⟨hi', hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t u => G u * tilt F t u) (F' := fun t u => G u * F u * tilt F t u)
    hn (Eventually.of_forall fun _ => by unfold tilt; fun_prop) hi'
    (by unfold tilt; fun_prop) ?_ (hj.norm.mul_const (exp (T^2/2))) ?_⟩
  · filter_upwards with u
    intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb u t (le_of_lt ht)) (norm_nonneg _)
  · filter_upwards with u
    intro t _
    have h := ((((hasDerivAt_id' t).mul_const (F u)).sub_const ((F u)^2/2)).exp).const_mul (G u)
    simpa only [tilt,one_mul,mul_assoc,mul_comm,mul_left_comm] using h

private theorem moment_around {F : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hf_int : Integrable F stdGauss) (hf2_int : Integrable (fun u => F u ^ 2) stdGauss)
    (hmom : (∫ u, F u ^ 2 ∂stdGauss) ≤ 4*σ^2) (y : ℝ) :
    (∫ u, (F u - y)^2 ∂stdGauss) ≤ (|y|+2*σ)^2 := by
    have heq : (fun u => (F u - y)^2) = fun u => (F u) ^ 2 - 2 * y * F u + y ^ 2 := by
      ext u; ring
    have h12 : Integrable (fun u => (F u) ^ 2 - 2 * y * F u) stdGauss :=
      hf2_int.sub (hf_int.const_mul (2 * y))
    rw [heq]
    rw [integral_add h12 (integrable_const (y ^ 2)),
        integral_sub hf2_int (hf_int.const_mul (2 * y)), integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hmean_sq : (∫ u, F u ∂stdGauss) ^ 2 ≤ (2 * σ) ^ 2 := by
      have := sq_integral_le_integral_sq stdGauss hf_int hf2_int
      nlinarith
    have hmean_abs : |∫ u, F u ∂stdGauss| ≤ 2 * σ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * σ)]
      exact Real.sqrt_le_sqrt hmean_sq
    have hcross : -2 * y * (∫ u, F u ∂stdGauss) ≤ 2 * |y| * (2 * σ) := by
      have h1 : |y * (∫ u, F u ∂stdGauss)| ≤ |y| * (2 * σ) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hmean_abs (abs_nonneg y)
      have h2 := neg_le_abs (y * (∫ u, F u ∂stdGauss))
      linarith
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
private theorem ratio_slope {F : ℝ → ℝ} {σ : ℝ} (hs : 0 ≤ σ) (hm : Measurable F)
    (hi : Integrable (fun u => F u ^ 2) stdGauss)
    (hb : (∫ u, F u ^ 2 ∂stdGauss) ≤ 4*σ^2) (y : ℝ) :
    let g := fun t => (∫ u, F u * tilt F t u ∂stdGauss) / (∫ u, tilt F t u ∂stdGauss)
    DifferentiableAt ℝ g y ∧ deriv g y ≤ (|y|+2*σ)^2 := by
  intro g
  have hf := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hd := tilt_deriv (G := fun _ => 1) hm measurable_const (integrable_const _)
    (by simpa only [one_mul] using hf) y
  simp only [one_mul] at hd
  obtain ⟨hw,hwf,hd⟩ := hd
  have hn := tilt_deriv hm hm hf (by simpa only [sq] using hi) y
  simp only [← sq] at hn
  obtain ⟨_,hwf₂,hn⟩ := hn
  let w := tilt F y
  let W := ∫ u, w u ∂stdGauss
  let N := ∫ u, F u * w u ∂stdGauss
  let M := ∫ u, F u ^ 2 * w u ∂stdGauss
  have hp : 0 < W := by
    refine lt_of_le_of_ne (integral_nonneg (fun u => (exp_pos _).le)) ?_
    intro h
    obtain ⟨u,hu⟩ := ((integral_eq_zero_iff_of_nonneg (fun u => (exp_pos _).le) hw).mp h.symm).exists
    exact (exp_pos _).ne' hu
  let S := fun u => (F u-y)^2
  let A := ∫ u, S u ∂stdGauss
  let C := exp (y^2/2 - A/2)
  have hs' : Integrable S stdGauss := by
    have he : S = fun u => F u^2 - 2*y*F u + y^2 := by funext; unfold S; ring
    rw [he]
    exact (hi.sub (hf.const_mul _)).add (integrable_const _)
  have h12 : Integrable (fun u => F u^2*w u - 2*y*(F u*w u)) stdGauss :=
    hwf₂.sub (hwf.const_mul _)
  have he : (fun u => S u*w u) = fun u => F u^2*w u - 2*y*(F u*w u) + y^2*w u := by
    funext; unfold S; ring
  have hsw : Integrable (fun u => S u*w u) stdGauss := by
    rw [he]
    exact h12.add (hw.const_mul _)
  have hcov : (∫ u, S u*w u - A*w u ∂stdGauss) ≤ ∫ u, C*(S u-A) ∂stdGauss := by
    refine integral_mono (hsw.sub (hw.const_mul _)) ((hs'.sub (integrable_const _)).const_mul _) ?_
    intro u
    change S u*w u - A*w u ≤ C*(S u-A)
    have hw' : w u = exp (y^2/2-S u/2) := by unfold w tilt S; congr 1; ring
    rw [← sub_mul,hw',mul_comm C]
    rcases le_total (S u) A with h|h
    · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by linarith)) (sub_nonpos.mpr h)
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sub_nonneg.mpr h)
  rw [integral_sub hsw (hw.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hs' (integrable_const _),integral_const,probReal_univ,one_smul,
    he,integral_add h12 (hw.const_mul _),integral_sub hwf₂ (hwf.const_mul _),
    integral_const_mul,integral_const_mul] at hcov
  change M - 2*y*N + y^2*W - A*W ≤ C*(A-A) at hcov
  have hdg := hn.div hd hp.ne'
  refine ⟨hdg.differentiableAt, ?_⟩
  have eq : deriv g y = (M * W - N * N) / W ^ 2 := hdg.deriv
  rw [eq]
  change (M * W - N * N) / W ^ 2 ≤ _
  apply le_trans _ (moment_around hs hf hi hb y)
  change _ ≤ A
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  have h : M - 2*y*N + y^2*W ≤ A*W := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h hp.le,sq_nonneg (N-y*W)]

theorem passing_decoder_slope {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {s : ℕ → Bool} (hp : ∀ p, stageTest k σ p s) (y : ℝ) :
    let g := g_c (BParam σ) (HParam σ) (stringToCode s)
    DifferentiableAt ℝ g y ∧ deriv g y ≤ (|y|+2*σ)^2 := by
  dsimp only
  have hc := stringToCode_mem_codeCube s
  have ha := admissible_f_min_g_c hk (BParam_nonneg σ) (HParam σ) σ hc
  have ho := (all_optimal_pairs hk hs ha).mpr
    ⟨s,hp,Eventually.of_forall fun _ => rfl,EventuallyEq.rfl⟩

  obtain ⟨_,had,hcost,_⟩ := optimal_posterior_representation hk hs (BParam_ge σ) (HParam_ge σ) ha ho
  have heq := (observation_ae_iff ha.1 ha.2.1 had.2.1 σ).mp
    (optimal_decoder_ae_eq hk ha had ho hcost)
  have heq' := Measure.eq_of_ae_eq heq (continuous_g_c_in_y _ _ hc)
    (continuous_g_c_in_y _ _ (postCode_mem_codeCube ha.1))
  rw [heq']
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  have hm : Measurable (fun u : ℝ => f (σ*u)) := ha.1.comp (measurable_const.mul measurable_id)
  have hi : Integrable (fun u => f (σ*u)^2) stdGauss := by
    have hr : Integrable (fun u : ℝ => 2 * (f (σ*u) - σ*u)^2 + 2 * (σ^2 * u^2)) stdGauss :=
      (ha.2.2.1.const_mul 2).add ((integrable_sq_stdGauss.const_mul (σ^2)).const_mul 2)
    refine hr.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f (σ*u) - 2*(σ*u))]

  have hb := second_moment_bound_of_le_zero hk ha (ho.le.trans (JStar_le_zero_cost hk.le))
  have he : g_c (BParam σ) (HParam σ) (postCode σ f) =
      fun t => (∫ u, f (σ*u) * tilt (fun v => f (σ*v)) t u ∂stdGauss) /
        (∫ u, tilt (fun v => f (σ*v)) t u ∂stdGauss) := by
    funext t
    rw [g_c_postCode_eq_ratio hs.le (BParam_ge σ) (HParam_ge σ) ha.1 hi hb,
      A_c_deriv_postCode_eq ha.1, A_c_postCode_eq ha.1]
    rfl
  rw [he]
  exact ratio_slope hs.le hm hi hb y

theorem passing_decoder_lipschitz {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {s : ℕ → Bool} (hp : ∀ p, stageTest k σ p s) {S x y : ℝ}
    (hx : |x| ≤ S) (hy : |y| ≤ S) :
    |g_c (BParam σ) (HParam σ) (stringToCode s) x -
      g_c (BParam σ) (HParam σ) (stringToCode s) y| ≤ (S+2*σ)^2 * |x-y| := by
  let g := g_c (BParam σ) (HParam σ) (stringToCode s)
  have hd : Differentiable ℝ g := fun t => (passing_decoder_slope hk hs hp t).1
  have hm : StrictMono g := passing_decoder_strictMono hk hs hp
  have aux (a b : ℝ) (ha : |a| ≤ S) (hb : |b| ≤ S) (hab : a < b) :
      |g b - g a| ≤ (S+2*σ)^2 * |b-a| := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope g hab hd.continuous.continuousOn hd.differentiableOn
    have ht' : |t| ≤ S := abs_le.mpr
      ⟨(abs_le.mp ha).1.trans ht.1.le,ht.2.le.trans (abs_le.mp hb).2⟩
    have h : deriv g t ≤ (S+2*σ)^2 := (passing_decoder_slope hk hs hp t).2.trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    rw [he] at h
    rw [abs_of_pos (sub_pos.mpr (hm hab)), abs_of_pos (sub_pos.mpr hab)]
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp h
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact aux x y hx hy h
  · simp [h]
  · exact aux y x hy hx h

end
end Witsenhausen
