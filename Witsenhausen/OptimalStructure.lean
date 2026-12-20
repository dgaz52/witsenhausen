module

public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section

/-!
# Exact cost of removing the means

Translating the first action by a constant can be undone inside the observation
argument of the second action. A second translation independently removes the
mean of the terminal state. The resulting cost identity gives a quantitative
bound for every admissible pair and forces both means to vanish at optimality.
-/

open MeasureTheory
namespace Witsenhausen

def terminalState (σ : ℝ) (a b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ*p.1 + a (σ*p.1) + b (σ*p.1 + a (σ*p.1) + p.2)

noncomputable def actionMean (σ : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ u, a (σ*u) ∂stdGauss

noncomputable def terminalMean (σ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  ∫ p, terminalState σ a b p ∂stdGaussProd

private theorem centered_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) :
    Integrable (fun x => (f x - ∫ t, f t ∂μ) ^ 2) μ ∧
    (∫ x, (f x - ∫ t, f t ∂μ) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - (∫ t, f t ∂μ) ^ 2 := by
  have h : Integrable f μ :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  let m := ∫ t, f t ∂μ
  have he : (fun x => (f x - m)^2) = (fun x => f x ^ 2 - (2*m)*f x + m^2) := by
    funext x
    ring
  have hd : Integrable (fun x => f x ^ 2 - (2*m)*f x) μ := hi.sub (h.const_mul (2*m))
  rw [he]
  refine ⟨hd.add (integrable_const _), ?_⟩
  rw [integral_add hd (integrable_const _), integral_sub hi (h.const_mul (2*m)),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  unfold m
  ring

private theorem split_control_cost {σ : ℝ} {a b : ℝ → ℝ} (k : ℝ)
    (ha : controlAdmissible σ a b) :
    controlCost k σ a b = k * (∫ u, a (σ*u)^2 ∂stdGauss) +
      ∫ p, terminalState σ a b p ^ 2 ∂stdGaussProd := by
  rw [controlCost_eq_witsCost, witsCost_eq_charges ((controlAdmissible_iff _ _ _).mp ha)]
  simp only [firstCharge, secondCharge, terminalState, add_sub_cancel_left, sub_neg_eq_add]

/-- Simultaneous removal of the first-action and terminal-state means. -/
theorem center_controls {σ : ℝ} {a b : ℝ → ℝ} (k : ℝ)
    (ha : controlAdmissible σ a b) :
    let m := actionMean σ a
    let n := terminalMean σ a b
    let c := fun x => a x - m
    let d := fun y => b (y+m) + m - n
    controlAdmissible σ c d ∧
      controlCost k σ c d = controlCost k σ a b - (k*m^2 + n^2) := by
  intro m n c d
  have hma := ha.1
  have hmb := ha.2.1
  have hmf : Measurable (fun u => a (σ*u)) := by fun_prop
  have hmg : Measurable (terminalState σ a b) := by unfold terminalState; fun_prop
  obtain ⟨h₁,e₁⟩ := centered_square hmf ha.2.2.1
  obtain ⟨h₂,e₂⟩ := centered_square hmg ha.2.2.2
  have ht : terminalState σ c d = fun p => terminalState σ a b p - n := by
    funext p
    unfold terminalState c d
    rw [show σ*p.1 + (a (σ*p.1) - m) + p.2 + m = σ*p.1 + a (σ*p.1) + p.2 by ring]
    ring
  have hc : controlAdmissible σ c d := by
    refine ⟨hma.sub measurable_const, ?_, h₁, ?_⟩
    · unfold d
      fun_prop
    · change Integrable (fun p => terminalState σ c d p ^ 2) stdGaussProd
      rw [ht]
      exact h₂
  refine ⟨hc, ?_⟩
  rw [split_control_cost k hc, split_control_cost k ha, ht]
  change (∫ u, c (σ*u)^2 ∂stdGauss) = (∫ u, a (σ*u)^2 ∂stdGauss) - m^2 at e₁
  change (∫ p, (terminalState σ a b p - n)^2 ∂stdGaussProd) =
    (∫ p, terminalState σ a b p ^ 2 ∂stdGaussProd) - n^2 at e₂
  rw [e₁,e₂]
  ring

theorem mean_penalty_le_gap {k σ : ℝ} {a b : ℝ → ℝ} (hk : 0 ≤ k)
    (ha : controlAdmissible σ a b) :
    k * actionMean σ a ^ 2 + terminalMean σ a b ^ 2 ≤
      controlCost k σ a b - controlMinCost k σ := by
  obtain ⟨hc,he⟩ := center_controls k ha
  have h := JStar_le_witsCost hk ((controlAdmissible_iff _ _ _).mp hc)
  rw [← controlMinCost_eq_JStar, ← controlCost_eq_witsCost, he] at h
  linarith

theorem optimal_means_zero {k σ : ℝ} {a b : ℝ → ℝ} (hk : 0 < k)
    (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    actionMean σ a = 0 ∧ terminalMean σ a b = 0 := by
  have h := mean_penalty_le_gap hk.le ha
  rw [ho, sub_self] at h
  have h₁ : k * actionMean σ a ^ 2 ≤ 0 := by linarith [sq_nonneg (terminalMean σ a b)]
  have h₂ := nonpos_of_mul_nonpos_right h₁ hk
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hk.le (sq_nonneg (actionMean σ a))]

/-- Both actions and both resulting states have mean zero at any global optimum.
The mean of the second action is taken under the actual observation law. -/
theorem optimal_actions_and_states_centered {k σ : ℝ} {a b : ℝ → ℝ} (hk : 0 < k)
    (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    actionMean σ a = 0 ∧
    (∫ u, σ*u + a (σ*u) ∂stdGauss) = 0 ∧
    (∫ p : ℝ × ℝ, b (σ*p.1 + a (σ*p.1) + p.2) ∂stdGaussProd) = 0 ∧
    terminalMean σ a b = 0 := by
  obtain ⟨ha₀,ht₀⟩ := optimal_means_zero hk ha ho
  have hma := ha.1
  have hmb := ha.2.1
  have hmf : Measurable (fun u => a (σ*u)) := by fun_prop
  have hmg : Measurable (terminalState σ a b) := by unfold terminalState; fun_prop
  have hi : Integrable (fun u => a (σ*u)) stdGauss :=
    ((memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).mpr ha.2.2.1).integrable
      (by norm_num)
  have ht : Integrable (terminalState σ a b) stdGaussProd :=
    ((memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).mpr ha.2.2.2).integrable
      (by norm_num)
  have hu : Integrable (fun u : ℝ => u) stdGauss :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      integrable_sq_stdGauss).integrable (by norm_num)
  have hu₀ : (∫ u : ℝ, u ∂stdGauss) = 0 := by
    simp [stdGauss]
  let F := fun u => σ*u + a (σ*u)
  have hf : Integrable F stdGauss := (hu.const_mul σ).add hi
  have hf₀ : (∫ u, F u ∂stdGauss) = 0 := by
    unfold F
    unfold actionMean at ha₀
    rw [integral_add (hu.const_mul σ) hi, integral_const_mul, hu₀, ha₀, mul_zero, add_zero]
  refine ⟨ha₀,hf₀,?_,ht₀⟩
  have hp : (∫ p : ℝ × ℝ, F p.1 ∂stdGaussProd) = 0 := by
    unfold stdGaussProd
    rw [integral_prod _ (hf.comp_fst stdGauss)]
    simp [hf₀]
  have he : (fun p : ℝ × ℝ => b (σ*p.1 + a (σ*p.1) + p.2)) =
      (fun p => terminalState σ a b p - F p.1) := by
    funext p
    unfold terminalState F
    ring
  unfold terminalMean at ht₀
  rw [he, integral_sub ht (hf.comp_fst stdGauss), ht₀, hp, sub_zero]

end Witsenhausen
