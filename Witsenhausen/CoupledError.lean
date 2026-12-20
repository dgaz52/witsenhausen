module

public import Witsenhausen.JointRecovery

@[expose] public section

/-!
# From local comparison to a coupled second-action error bound

On the complement of the truncation square, the larger absolute coordinate
exceeds the cutoff. Its square is bounded by the sum of the two one-dimensional
tail integrands, avoiding a separate fourth moment estimate.
-/

open MeasureTheory
namespace Witsenhausen

private noncomputable def tailSq (R : ℝ) :=
  Set.indicator {u : ℝ | R < |u|} (fun u => u^2)

private theorem tail_nonneg (R x : ℝ) : 0 ≤ tailSq R x :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

private theorem tail_max {R u v : ℝ} (h : R < max |u| |v|) :
    max |u| |v| ^ 2 ≤ tailSq R u + tailSq R v := by
  rcases le_total |v| |u| with hu|hv
  · rw [max_eq_left hu] at h ⊢
    have e : tailSq R u = u^2 := Set.indicator_of_mem h _
    rw [sq_abs,e]
    exact le_add_of_nonneg_right (tail_nonneg _ _)
  · rw [max_eq_right hv] at h ⊢
    have e : tailSq R v = v^2 := Set.indicator_of_mem h _
    rw [sq_abs,e]
    exact le_add_of_nonneg_left (tail_nonneg _ _)

theorem coupled_square_bound {R K L δ : ℝ} (hr : 1 ≤ R)
    {D : ℝ → ℝ} (hi : Integrable (fun u => D u ^ 2) stdGauss)
    {Z : ℝ × ℝ → ℝ}
    (hlocal : ∀ u v, |u| ≤ R → |v| ≤ R → |Z (u,v)| ≤ δ + L * |D u|)
    (hglobal : ∀ u v, R < max |u| |v| → |Z (u,v)| ≤ K * max |u| |v|) :
    (∫ q, Z q ^ 2 ∂stdGaussProd) ≤ 2*δ^2 + 2*L^2 * (∫ u, D u ^ 2 ∂stdGauss) +
      6*K^2 * Real.exp (-R^2/4) := by
  have hm : MeasurableSet {u : ℝ | R < |u|} := measurableSet_lt measurable_const continuous_abs.measurable
  have ht : Integrable (tailSq R) stdGauss := integrable_sq_stdGauss.indicator hm
  have htail : (∫ u, tailSq R u ∂stdGauss) ≤ 3 * Real.exp (-R^2/4) := by
    unfold tailSq
    rw [integral_indicator hm]
    exact stdGauss_tail_sq_integral_le (by linarith)
  let F := fun u => 2*δ^2 + 2*L^2 * D u ^ 2
  have hF : Integrable F stdGauss := (integrable_const _).add (hi.const_mul _)
  have hG : Integrable (fun q : ℝ × ℝ => tailSq R q.1 + tailSq R q.2) stdGaussProd :=
    (ht.comp_fst stdGauss).add (ht.comp_snd stdGauss)
  calc
    _ ≤ ∫ q : ℝ × ℝ, F q.1 + K^2 * (tailSq R q.1 + tailSq R q.2) ∂stdGaussProd := by
      apply integral_mono_of_nonneg (ae_of_all _ fun q => sq_nonneg _)
        ((hF.comp_fst stdGauss).add (hG.const_mul _))
      apply ae_of_all
      rintro ⟨u,v⟩
      change Z (u,v) ^ 2 ≤ F u + K^2 * (tailSq R u + tailSq R v)
      rcases le_or_gt (max |u| |v|) R with h|h
      · apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _)
          (add_nonneg (tail_nonneg _ _) (tail_nonneg _ _)))
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hlocal u v (max_le_iff.mp h).1
          (max_le_iff.mp h).2) 2).trans ?_
        unfold F
        nlinarith only [sq_nonneg (δ - L * |D u|), congrArg (fun t => L^2*t) (sq_abs (D u))]
      · apply le_add_of_nonneg_of_le (by unfold F; positivity)
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hglobal u v h) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (tail_max h) (sq_nonneg _)
    _ ≤ _ := by
      unfold stdGaussProd at hG ⊢
      rw [integral_add (hF.comp_fst stdGauss) (hG.const_mul _),integral_const_mul,
        integral_add (ht.comp_fst stdGauss) (ht.comp_snd stdGauss)]
      rw [integral_fun_fst F,integral_fun_fst (tailSq R),integral_fun_snd (tailSq R)]
      unfold F
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,integral_const_mul]
      simp only [probReal_univ,one_smul]
      linarith only [mul_le_mul_of_nonneg_left htail (sq_nonneg K)]

end Witsenhausen
