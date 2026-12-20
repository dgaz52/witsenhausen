module
public import Witsenhausen.NamedRecovery
public import Witsenhausen.NamedCriterion
@[expose] public section

/-! A rational series for the value and almost sure convergence of the
two realized actions along the full sequence of recovered policies. -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Witsenhausen.Numeric.Named

variable {k σ : ℝ} {f g : ℚ → ℚ}

def estimate (f g : ℚ → ℚ) (p : ℕ) := (solveNamed f g (tol p)).cost

theorem exact_value (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) :
    let v := fun p => (estimate f g p:ℝ)
    Summable (fun n => |v (n+2)-v (n+1)|) ∧
    v 1 + ∑' n, (v (n+2)-v (n+1)) = controlMinCost k σ ∧
    ∀ N, |controlMinCost k σ - (v 1 + ∑ n ∈ Finset.range N, (v (n+2)-v (n+1)))| ≤
      (2:ℝ)^(-((N+1:ℕ):ℤ)) := by
  intro v
  have hv (p : ℕ) (_ : 1 ≤ p) : |v p-controlMinCost k σ| ≤ (2:ℝ)^(-(p:ℤ)) := by
    apply le_trans (solveNamed_correct hk hs hf hg (tol_pos p)).1.le
    rw [zpow_neg,zpow_natCast,← one_div]
    unfold tol
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  exact ⟨valueSeries_summable_abs hv,valueSeries_tsum_eq hv,valueSeries_tail_bound hv⟩

private theorem ae_limit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → α → ℝ} {b : α → ℝ} (ha : ∀ n, MemLp (a n) 2 μ) (hb : MemLp b 2 μ)
    (he : ∀ n, (∫ x, (a n x-b x)^2 ∂μ) ≤ (tol n:ℝ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
  let F := fun n x => (a n x-b x)^2
  have hi (n) : Integrable (F n) μ := ((ha n).sub hb).integrable_sq
  have hsum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ summable_geometric_two
    intro n
    simp only [F,Real.norm_of_nonneg (sq_nonneg _)]
    refine (he n).trans ?_
    simp only [tol,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    rw [show (1:ℝ)/2^(n+1) = (1/2:ℝ)^(n+1) by rw [div_pow,one_pow]]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have hfin : ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ ≠ ∞ := by
    have eq (n) : ∫⁻ x, ‖F n x‖ₑ ∂μ = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hi n).norm, ENNReal.coe_nnreal_eq]
      simp only [coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (μ := μ) (fun x => abs_nonneg (F n x)))]
    rw [funext eq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum.abs)
  have hae : ∀ᵐ x ∂μ, (∑' n, ‖F n x‖ₑ) < ∞ := by
    apply ae_lt_top' (AEMeasurable.tsum fun i => (hi i).1.eNorm)
    rw [lintegral_tsum (fun i => (hi i).1.eNorm)]
    exact hfin
  filter_upwards [hae] with x hx
  have ht : Summable (fun n => F n x) :=
    .of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)
  have h := ht.tendsto_atTop_zero.sqrt
  simp only [F,Real.sqrt_sq_eq_abs,Real.sqrt_zero] at h
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using h)

private theorem action_lp {σ : ℝ} {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) :
    MemLp (fun u => a (σ*u)) 2 stdGauss ∧
    MemLp (fun q : ℝ × ℝ => b (σ*q.1 + a (σ*q.1) + q.2)) 2 stdGaussProd := by
  have hma := ha.1
  have hmb := ha.2.1
  have h₁ := (memLp_two_iff_integrable_sq
    (show Measurable (fun u => a (σ*u)) by fun_prop).aestronglyMeasurable).mpr ha.2.2.1
  have h₂ := (memLp_two_iff_integrable_sq
    (show Measurable (fun q : ℝ × ℝ => σ*q.1 + a (σ*q.1) + b (σ*q.1 + a (σ*q.1) + q.2))
      by fun_prop).aestronglyMeasurable).mpr ha.2.2.2
  have hu := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    integrable_sq_stdGauss
  have hF : MemLp (fun u => σ*u + a (σ*u)) 2 stdGauss := (hu.const_mul σ).add h₁
  have hG : MemLp (fun q : ℝ × ℝ => σ*q.1 + a (σ*q.1)) 2 stdGaussProd :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hF.integrable_sq.comp_fst stdGauss)
  have eq : ((fun q : ℝ × ℝ => σ*q.1 + a (σ*q.1) + b (σ*q.1 + a (σ*q.1) + q.2)) -
      (fun q => σ*q.1 + a (σ*q.1))) = (fun q => b (σ*q.1 + a (σ*q.1) + q.2)) := by
    funext q
    simp
  exact ⟨h₁,eq ▸ h₂.sub hG⟩


theorem realized_of_bound {A B : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (ha : controlAdmissible σ a b) (hp : ∀ n, controlAdmissible σ (A n) (B n))
    (he : ∀ n, jointError σ (A n) (B n) a b < tol n) :
    (∀ᵐ u ∂stdGauss, Tendsto (fun n => A n (σ*u)) atTop (𝓝 (a (σ*u)))) ∧
    ∀ᵐ q ∂stdGaussProd, Tendsto (fun n => B n (σ*q.1 + A n (σ*q.1) + q.2)) atTop
      (𝓝 (b (σ*q.1 + a (σ*q.1) + q.2))) := by
  constructor
  · apply ae_limit (a := fun n u => A n (σ*u)) (fun n => (action_lp (hp n)).1) (action_lp ha).1
    intro n
    refine le_trans ?_ (he n).le
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · apply ae_limit (a := fun n q => B n (σ*q.1+A n (σ*q.1)+q.2))
      (fun n => (action_lp (hp n)).2) (action_lp ha).2
    intro n
    refine le_trans ?_ (he n).le
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

theorem realized_limits (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    let P := fun n => recover hk hs hf hg hu (tol n) (tol_pos n)
    let A := fun n => (P n).first σ
    let B := fun n => (P n).decoder.eval
    (∀ᵐ u ∂stdGauss, Tendsto (fun n => A n (σ*u)) atTop (𝓝 (a (σ*u)))) ∧
    ∀ᵐ q ∂stdGaussProd, Tendsto (fun n => B n (σ*q.1 + A n (σ*q.1) + q.2)) atTop
      (𝓝 (b (σ*q.1 + a (σ*q.1) + q.2))) := by
  intro P A B
  have hp (n : ℕ) := recover_correct hk hs hf hg hu (tol n) (tol_pos n)
  have he (n : ℕ) := (hp n).2.2 a b ha ho
  exact realized_of_bound (A := A) (B := B) ha (fun n => (hp n).1) he

end Witsenhausen.Numeric.Named
