module

public import Witsenhausen.FirstRecovery

@[expose] public section

/-!
# Admissible replacement and cost control

A measurable second action of linear growth preserves admissibility.
The mean-square errors of the two actions on common source and noise
samples give a cost bound with a free positive parameter.
-/

open MeasureTheory
namespace Witsenhausen.Numeric

private theorem action_moments {σ : ℝ} {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) :
    MemLp (fun u => a (σ*u)) 2 stdGauss ∧
    MemLp (fun q : ℝ × ℝ => σ*q.1 + a (σ*q.1)) 2 stdGaussProd ∧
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
  exact ⟨h₁,hG,eq ▸ h₂.sub hG⟩

theorem replace_second {σ B : ℝ} {a b c : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (hc : Measurable c) (hb : ∀ y, |c y| ≤ 2*|y| + B) : controlAdmissible σ a c := by
  refine ⟨ha.1,hc,ha.2.2.1,?_⟩
  have hma := ha.1
  have hx := (action_moments ha).2.1
  have hv : MemLp (fun q : ℝ × ℝ => q.2) 2 stdGaussProd :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_sq_stdGauss.comp_snd stdGauss)
  have hy : MemLp (fun q : ℝ × ℝ => σ*q.1 + a (σ*q.1) + q.2) 2 stdGaussProd := hx.add hv
  have hz : MemLp (fun q : ℝ × ℝ => c (σ*q.1 + a (σ*q.1) + q.2)) 2 stdGaussProd := by
    refine ((hy.norm.const_mul 2).add (memLp_const B)).mono'
      (show Measurable (fun q : ℝ × ℝ => c (σ*q.1 + a (σ*q.1) + q.2))
        by fun_prop).aestronglyMeasurable ?_
    filter_upwards with q
    simp only [Pi.add_apply,Real.norm_eq_abs]
    exact hb _
  exact (hx.add hz).integrable_sq

private theorem young_sq {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    x^2 ≤ (1+t)*y^2 + (1+1/t)*(x-y)^2 := by
  field_simp
  nlinarith [sq_nonneg (t*y - (x-y))]

private theorem point_cost {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (x a b f g : ℝ) :
    k*a^2 + (x+a+b)^2 ≤ (1+t)*(k*f^2 + (x+f+g)^2) +
      (1+1/t)*(k+2)*((a-f)^2 + (b-g)^2) := by
  have h : (x+a+b-(x+f+g))^2 ≤ 2*((a-f)^2 + (b-g)^2) := by
    nlinarith [sq_nonneg ((a-f)-(b-g))]
  have h' : k*(a-f)^2 + (x+a+b-(x+f+g))^2 ≤ (k+2)*((a-f)^2 + (b-g)^2) := by
    nlinarith [mul_nonneg hk (sq_nonneg (b-g))]
  linarith only [mul_le_mul_of_nonneg_left (young_sq ht a f) hk,
    young_sq ht (x+a+b) (x+f+g),mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+1/t by positivity)]

theorem joint_cost_bound {σ k t δ : ℝ} {a b f g : ℝ → ℝ} (hk : 0 ≤ k) (ht : 0 < t)
    (ha : controlAdmissible σ a b) (hf : controlAdmissible σ f g)
    (hδ : jointError σ a b f g ≤ δ) :
    controlCost k σ a b ≤ (1+t) * controlCost k σ f g + (1+1/t)*(k+2)*δ := by
  have ha' := action_moments ha
  have hf' := action_moments hf
  have h1 : Integrable (fun u => (a (σ*u) - f (σ*u))^2) stdGauss :=
    (ha'.1.sub hf'.1).integrable_sq
  have h2 : Integrable (fun q : ℝ × ℝ => (b (σ*q.1 + a (σ*q.1) + q.2) -
      g (σ*q.1 + f (σ*q.1) + q.2))^2) stdGaussProd :=
    (ha'.2.2.sub hf'.2.2).integrable_sq
  have he : (∫ q : ℝ × ℝ, (a (σ*q.1) - f (σ*q.1))^2 ∂stdGaussProd) =
      ∫ u, (a (σ*u) - f (σ*u))^2 ∂stdGauss := by
    unfold stdGaussProd
    rw [integral_prod _ (h1.comp_fst stdGauss)]
    simp
  have hc : 0 ≤ (1+1/t)*(k+2) := by positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ hc))
  unfold controlCost jointError
  erw [← he,← integral_add (h1.comp_fst stdGauss) h2,← integral_const_mul,← integral_const_mul]
  have hfi := ((hf.2.2.1.comp_fst stdGauss).const_mul k).add hf.2.2.2
  have hdi := (h1.comp_fst stdGauss).add h2
  erw [← integral_add (hfi.const_mul (1+t)) (hdi.const_mul ((1+1/t)*(k+2)))]
  exact integral_mono (((ha.2.2.1.comp_fst stdGauss).const_mul k).add ha.2.2.2)
    ((hfi.const_mul (1+t)).add (hdi.const_mul ((1+1/t)*(k+2))))
    (fun q => point_cost hk ht _ _ _ _ _)

/-- Explicit sufficient accuracy in joint mean square for a prescribed
cost tolerance. The threshold involves only rational operations. -/
theorem joint_cost_tolerance {σ k ε : ℝ} {a b f g : ℝ → ℝ}
    (hk : 0 ≤ k) (he : 0 < ε) (ha : controlAdmissible σ a b)
    (hf : controlAdmissible σ f g) (ho : controlCost k σ f g = controlMinCost k σ)
    (hδ : jointError σ a b f g ≤ ε / (2*(1+2*(k*σ^2+1)/ε)*(k+2))) :
    controlCost k σ a b < controlMinCost k σ + ε := by
  let t := ε / (2*(k*σ^2+1))
  have ht : 0 < t := by unfold t; positivity
  have hu : controlMinCost k σ < k*σ^2+1 := by
    rw [controlMinCost_eq_JStar]
    linarith [JStar_le_zero_cost (σ := σ) hk]
  have heq : 1/t = 2*(k*σ^2+1)/ε := by unfold t; rw [one_div,inv_div]
  have h1 : t * controlMinCost k σ < ε/2 := by
    refine (mul_lt_mul_of_pos_left hu ht).trans_eq ?_
    unfold t
    have : 0 < k*σ^2+1 := by positivity
    field_simp
  have h2 : (1+1/t)*(k+2)*(ε / (2*(1+2*(k*σ^2+1)/ε)*(k+2))) = ε/2 := by
    rw [heq]
    have : 0 < 1+2*(k*σ^2+1)/ε := by positivity
    have : 0 < k+2 := by positivity
    field_simp
  have h := joint_cost_bound hk ht ha hf hδ
  rw [ho,h2] at h
  linarith

end Witsenhausen.Numeric
