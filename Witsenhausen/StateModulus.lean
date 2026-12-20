module
public import Witsenhausen.StateTransfer
@[expose] public section
open MeasureTheory Real
namespace Witsenhausen.Numeric.Named

noncomputable def errorCap (S m C R h : ℝ) :=
  let A := 2*(S*R+h)+C
  2*A*(4*A*h/m+4*h)+(24*S^2+4*C^2)/(1+R^2/4)

theorem sandwich_integral {S m σ C R h : ℝ} {f G : ℝ → ℝ}
    (hm : 0 < m) (hs : m ≤ σ) (hS : σ ≤ S) (hr : 0 ≤ R) (hh : 0 < h)
    (hc : 0 ≤ C) (hf : Monotone f) (hg : Measurable G)
    (he : ∀ x, |f x| ≤ 2*|x|+C) (ht : ∀ u, |G u| ≤ 2*(S*R+h)+C)
    (ho : ∀ u, R < |u| → G u = 0)
    (hw : ∀ u, |u| ≤ R → f (σ*u-h) ≤ G u ∧ G u ≤ f (σ*u+h)) :
    (∫ u, (G u - f (σ*u))^2 ∂stdGauss) ≤ errorCap S m C R h := by
  have hp := hm.trans_le hs
  have hq := hp.trans_le hS
  let g := fun x => G (x/σ)
  have hx (u : ℝ) : g (σ*u) = G u := by simp [g,mul_div_cancel_left₀ _ hp.ne']
  have hb := first_mse_bound (g := g) (T := 2*(S*R+h)+C) hp hr hh hc (by positivity)
    hf (hg.comp (measurable_id.div_const _)) he (fun _ => ht _)
    (fun u hu => (hx u).trans (ho _ hu)) (by
      intro x hl
      have hu : |x/σ| ≤ R := by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]; exact hl
      have hw' := hw _ hu
      rw [mul_div_cancel₀ x hp.ne'] at hw'
      unfold g
      constructor <;> linarith)
  dsimp only at hb
  simp only [hx, max_eq_left (by gcongr : 2*(σ*R+h)+C ≤ 2*(S*R+h)+C)] at hb
  apply hb.trans
  unfold errorCap
  dsimp only
  apply add_le_add
  · gcongr
  · rw [div_eq_mul_one_div (24*S^2+4*C^2)]
    have ht' : exp (-R^2/4) ≤ 1/(1+R^2/4) := by
      rw [neg_div, exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (R^2/4)])
    exact mul_le_mul (by gcongr) ht' (exp_pos _).le (by positivity)

theorem state_parameter_bound {k l σ τ S m C R h d B H : ℝ} {c : ℕ → ℝ}
    (hk : 0 < k) (hl : k ≤ l) (hm : 0 < m) (hs : m ≤ σ) (ht : σ ≤ τ) (hS : τ ≤ S)
    (hr : 0 ≤ R) (hh : 0 < h) (hC : 0 ≤ C) (hB : 0 ≤ B) (hc : c ∈ CodeCube)
    (h1 : ∀ x, |f_min k B H c x| ≤ 2*|x|+C)
    (h2 : ∀ x, |f_min l B H c x| ≤ 2*|x|+C)
    (hd : τ-σ ≤ d)
    (hb : (l-k)*(2*(S*R+h)+C+S*R) < k*(h-d*R)) :
    (∫ u, (f_min l B H c (τ*u) - f_min k B H c (σ*u))^2 ∂stdGauss) ≤
      4*errorCap S m C R h := by
  have hp := hm.trans_le hs
  have hq := hp.trans_le ht
  have hr' := hq.trans_le hS
  let F := f_min k B H c
  let G := f_min l B H c
  have hF : Monotone F := f_min_mono hk hB _ hc
  have hG : Monotone G := f_min_mono (hk.trans_le hl) hB _ hc
  let g := fun u => if |u| ≤ R then G (τ*u) else 0
  have hg : Measurable g := by
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (hG.measurable.comp (measurable_const.mul measurable_id)) measurable_const
  have hy (u : ℝ) (hu : |u| ≤ R) : |τ*u| ≤ S*R := by
    rw [abs_mul,abs_of_pos hq]; gcongr
  have hcap (u : ℝ) : |g u| ≤ 2*(S*R+h)+C := by
    unfold g
    split
    next hu => exact (h2 _).trans (by linarith [hy u hu])
    next => rw [abs_zero]; positivity
  have hout (u : ℝ) (hu : R < |u|) : g u = 0 := ite_eq_right (not_le.mpr hu)
  have h3 := sandwich_integral hm hs (ht.trans hS) hr hh hC hF hg h1 hcap hout (by
    intro u hu
    have hx : |σ*u| ≤ S*R := by rw [abs_mul,abs_of_pos hp]; gcongr; exact ht.trans hS
    have hw : |σ*u-τ*u| ≤ d*R := by
      rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
      exact mul_le_mul hd hu (abs_nonneg _) ((sub_nonneg.mpr ht).trans hd)
    rw [show g u = G (τ*u) from ite_eq_left hu]
    exact tilt_sandwich hk hl hc hB h1 hw hh
      ((mul_le_mul_of_nonneg_left (by linarith [hy u hu]) (sub_nonneg.mpr hl)).trans_lt hb))
  have h4 := sandwich_integral hm (hs.trans ht) hS hr hh hC hG hg h2 hcap hout (by
    intro u hu
    rw [show g u = G (τ*u) from ite_eq_left hu]
    exact ⟨hG (by linarith),hG (by linarith)⟩)
  have hi {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ → ℝ} (ha : Monotone a)
      (he : ∀ x, |a x| ≤ 2*|x|+C) : Integrable (fun u => (g u - a (ρ*u))^2) stdGauss := by
    have hi := first_mse_integrable (σ := ρ) (g := fun x => g (x/ρ)) ha
      (hg.comp (measurable_id.div_const _)) he (fun _ => hcap _)
    simpa only [mul_div_cancel_left₀ _ hρ.ne'] using hi
  have hi1 := hi hp hF h1
  have hi2 := hi hq hG h2
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hi1.add hi2).const_mul 2) ?_) ?_
  · filter_upwards with u
    dsimp only [Pi.add_apply,F,G]
    nlinarith [sq_nonneg (2*g u - f_min k B H c (σ*u) - f_min l B H c (τ*u))]
  · erw [integral_const_mul,integral_add hi1 hi2]
    linarith only [h3,h4]

end Witsenhausen.Numeric.Named
