module

public import Witsenhausen.AllOptimalControls
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Strict ordering of optimal first states

After translating the Gaussian density, differentiation acts on the density
and the quadratic residual, without differentiating the estimated policy.
Stationarity then recovers the input from each minimizing output.
-/

open MeasureTheory ProbabilityTheory Filter Real Topology

namespace Witsenhausen
noncomputable section

private def K (g : ℝ → ℝ) (t y : ℝ) :=
  exp (-(y-t)^2/2) * (t-g y)^2

private def D (g : ℝ → ℝ) (t y : ℝ) :=
  exp (-(y-t)^2/2) * ((y-t)*(t-g y)^2 + 2*(t-g y))

private theorem kernel_deriv (g : ℝ → ℝ) (t y : ℝ) :
    HasDerivAt (fun s => K g s y) (D g t y) t := by
  have h := (((((hasDerivAt_id' t).const_sub y).pow 2).neg.div_const 2).exp).mul
    (((hasDerivAt_id' t).sub_const (g y)).pow 2)
  convert h using 1
  · rfl
  simp only [D, Pi.neg_apply, Pi.pow_apply]
  ring

private theorem kernel_bound (g : ℝ → ℝ) (B T t y : ℝ) (hb : 0 ≤ B)
    (hg : |g y| ≤ 2*|y|+B) (ht : |t| ≤ T) :
    let b := 3 * exp (3*(T+B) + (T+6)^2) * exp (-(1/4)*y^2)
    ‖K g t y‖ ≤ b ∧ ‖D g t y‖ ≤ b := by
  intro b
  have hT := (abs_nonneg t).trans ht
  let L := T+B+2*|y|
  have hL : 0 ≤ L := by unfold L; positivity
  have he : L ≤ exp L := by linarith [add_one_le_exp L]
  have h1 : 1 ≤ exp L := one_le_exp_iff.mpr hL
  have ha : |t-g y| ≤ exp L := by
    apply le_trans _ he
    unfold L
    linarith [abs_sub t (g y)]
  have hy : |y-t| ≤ exp L := by
    apply le_trans _ he
    unfold L
    linarith [abs_sub y t,abs_nonneg y]
  have h2 : |t-g y|^2 ≤ exp L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h3 : exp L ^ 2 ≤ exp L ^ 3 := pow_le_pow_right₀ h1 (by decide)
  have h4 : exp L ≤ exp L ^ 3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
  have hd : |(y-t)*(t-g y)^2 + 2*(t-g y)| ≤ 3*exp L^3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul hy h2 (sq_nonneg _) (exp_pos _).le]
  have hbound : exp (-(y-t)^2/2) * (3*exp L^3) ≤ b := by
    have hyt : y*t ≤ |y| * T := by
      apply (le_abs_self (y*t)).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    have hineq : -(y-t)^2/2 + 3*L ≤ 3*(T+B)+(T+6)^2 + (-(1/4)*y^2) := by
      unfold L
      nlinarith [sq_nonneg (|y|/2 - (T+6)),sq_abs y,sq_nonneg t]
    unfold b
    rw [← exp_nat_mul, mul_left_comm, mul_assoc 3,
      ← exp_add, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith)) (by norm_num)
  unfold K D
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_mul,abs_pow,abs_mul,abs_of_pos (exp_pos _)]
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith : |t-g y|^2 ≤ 3*exp L^3)
    (exp_pos _).le).trans hbound, (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans hbound⟩

theorem differentiable_R_c {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ}
    (hc : c ∈ CodeCube) : Differentiable ℝ (R_c B H c) := by
  let g := g_c B H c
  have hg : Continuous g := continuous_g_c_in_y B H hc
  have he : R_c B H c = fun t => (√(2*π))⁻¹ * ∫ y, K g t y := by
    funext t
    have hm : Measurable (fun y => (t-g y)^2) := by fun_prop
    unfold R_c stdGauss
    rw [← integral_map (φ := fun v : ℝ => t+v) (by fun_prop) hm.aestronglyMeasurable,
      gaussianReal_map_const_add, zero_add, integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,smul_eq_mul,K,mul_assoc]
  rw [he]
  intro t
  apply DifferentiableAt.const_mul
  let T := |t|+1
  let b := fun y : ℝ => 3 * exp (3*(T+B)+(T+6)^2) * exp (-(1/4)*y^2)
  have hi : Integrable b := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul _
  have hb (s y : ℝ) (hs : |s| ≤ T) : ‖K g s y‖ ≤ b y ∧ ‖D g s y‖ ≤ b y :=
    kernel_bound g B T s y hB (abs_clippedDecoder_le hB H _ _ _) hs
  have ht : |t| < T := by unfold T; linarith
  have hn : {s : ℝ | |s| < T} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have hk (s : ℝ) : AEStronglyMeasurable (K g s) volume := by unfold K; fun_prop
  have hk' : AEStronglyMeasurable (D g t) volume := by unfold D; fun_prop
  have hi' := hi.mono' (hk t) (Eventually.of_forall fun y => (hb t y ht.le).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn (Eventually.of_forall hk) hi' hk'
    (Eventually.of_forall fun y s hs => (hb s y (le_of_lt hs)).2) hi
    (Eventually.of_forall fun y s _ => kernel_deriv g s y)).2.differentiableAt

/-- An optimal output uniquely determines the input, even at a tie. -/
theorem minimizing_state_stationary {k B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ}
    (hc : c ∈ CodeCube) {x t : ℝ} (ht : IsMinOn (Q_c k B H c x) Set.univ t) :
    2*k*(t-x) + deriv (R_c B H c) t = 0 := by
  have hm : IsLocalMin (Q_c k B H c x) t := ht.isLocalMin Filter.univ_mem
  have hd := ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul k).add
    ((differentiable_R_c hB H hc t).hasDerivAt)
  have hz := hm.hasDerivAt_eq_zero hd
  push_cast at hz
  norm_num at hz
  linarith

theorem minimizing_states_strictly_ordered {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) {x y s t : ℝ}
    (hs : IsMinOn (Q_c k B H c x) Set.univ s)
    (ht : IsMinOn (Q_c k B H c y) Set.univ t) (hxy : x < y) : s < t := by
  apply lt_of_le_of_ne (minimizer_mono hk hs ht hxy)
  rintro rfl
  nlinarith [minimizing_state_stationary hB H hc hs, minimizing_state_stationary hB H hc ht]

theorem strictMono_f_min {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) : StrictMono (f_min k B H c) :=
  fun x y hxy => minimizing_states_strictly_ordered hk hB H hc
    (f_min_isMinOn hk hB H hc x) (f_min_isMinOn hk hB H hc y) hxy

theorem optimal_first_state_strict_representative {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {f g : ℝ → ℝ} (ha : Admissible σ f g) (ho : witsCost k σ f g = JStar k σ) :
    ∃ F : ℝ → ℝ, StrictMono F ∧ ∀ᵐ u ∂stdGauss, f (σ*u) = F (σ*u) := by
  obtain ⟨s,_,hf,_⟩ := (all_optimal_pairs hk hs ha).mp ho
  exact ⟨_, strictMono_f_min hk (BParam_nonneg σ) _ (stringToCode_mem_codeCube s),hf⟩

end
end Witsenhausen
