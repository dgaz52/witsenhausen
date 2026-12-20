module
public import Witsenhausen.StateModulus
@[expose] public section
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named
open FiniteRule

noncomputable def dev (f g : ℝ → ℝ) := ∫ u, (f u-g u)^2 ∂stdGauss
noncomputable def state (A : Answer) (u : ℝ) := u + A.first 1 u

theorem normalized (A : Answer) {σ : ℝ} (hs : 0 < σ) (u : ℝ) :
    σ*u + A.first σ (σ*u) = state A u := by
  simp [state,Answer.first,mul_div_cancel_left₀ _ hs.ne']

theorem triangle {a b c : ℝ → ℝ}
    (h1 : Integrable (fun u => (a u-b u)^2) stdGauss)
    (h2 : Integrable (fun u => (c u-b u)^2) stdGauss) :
    dev a c ≤ 2*(dev a b+dev c b) := by
  unfold dev
  erw [← integral_add h1 h2, ← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((h1.add h2).const_mul 2)
  filter_upwards with u
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (a u+c u-2*b u)]

noncomputable def exactState (l τ : ℝ) (s : ℕ → Bool) (u : ℝ) :=
  f_min l (BParam τ) (HParam τ) (stringToCode s) (τ*u)

theorem row_dev {l τ : ℚ} (hl : 0 < l) (ht : 0 < τ) (p : ℕ) (s : ℕ → Bool) :
    let a := state (pathPolicy l τ p s)
    let b := exactState l τ s
    Integrable (fun u => (a u-b u)^2) stdGauss ∧ dev a b ≤ budgetQ l τ p := by
  let _ : Family := chosenFamily l τ hl ht
  have hl' := (Rat.cast_pos (K := ℝ)).mpr hl
  have ht' := (Rat.cast_pos (K := ℝ)).mpr ht
  have he : state (pathPolicy l τ p s) = fun u =>
      FiniteRule.rowPolicy l τ p (FiniteRule.stringToRect l τ p s) (τ*u) := by
    funext u
    rw [← normalized _ ht',path_eq _ _ hl ht,pathFirst_eq]
    unfold pathFirst
    ring
  dsimp only
  rw [he]
  constructor
  · refine first_mse_integrable (C := Real.sqrt (DParam τ / l)) (f_min_mono hl' (BParam_nonneg τ) _ (stringToCode_mem_codeCube s))
      (FiniteRule.measurable_rowPolicy _ _ _ _) ?_ (row_abs_grid l τ p s)
    exact fun x => minimizer_abs_le hl' (DParam_pos τ).le (R_c_nonneg _ _ _)
      (R_c_zero_le (BParam_nonneg τ) _ (stringToCode_mem_codeCube s))
      (f_min_isMinOn hl' (BParam_nonneg τ) _ (stringToCode_mem_codeCube s) x)
  · have h := row_error hl' ht' p s
    refine h.trans (le_trans ?_ (budgetQ_spec hl ht p))
    have hr : 0 ≤ rowBound l τ p := le_trans (integral_nonneg fun _ => sq_nonneg _) h
    unfold pathBudget jointBound
    dsimp only
    apply le_add_of_nonneg_right
    positivity

theorem distance {l τ : ℚ} (hl : 0 < l) (ht : 0 < τ) (p : ℕ) (s t : ℕ → Bool) (d : ℕ) :
    let a := pathPolicy l τ p s
    let b := pathPolicy l τ p t
    Accurate (dev (state a) (state b)) (firstDistance a b d) d := by
  intro a b
  have h : dev (state a) (state b) = firstMSE 1 a b := by simp [dev,state,firstMSE]
  rw [h]
  apply firstDistance_spec (by norm_num)
  · exact lt_of_lt_of_le (by decide : 0 < 2) (radius_transfer l τ hl ht p).1
  · simp only [a,pathPolicy,packPolicy,List.length_ofFn]
    change 0 < max 1 (params l τ p).nu
    omega
  · rfl
  · simp only [a,b,pathPolicy,packPolicy,List.length_ofFn]

end Witsenhausen.Numeric.Named
