module
public import Witsenhausen.EffectiveRecovery
@[expose] public section

/-! Transport an admissible policy between parameter values. Keeping the
intermediate state fixed preserves the entire observation and the terminal
loss on the same Gaussian draws. Only the first effort changes. -/

open MeasureTheory
namespace Witsenhausen.Numeric
noncomputable section

def transport (σ τ : ℝ) (a : ℝ → ℝ) (x : ℝ) :=
  a (σ*(x/τ)) + (σ-τ)*(x/τ)

theorem transport_eval {τ : ℝ} (ht : 0 < τ) (σ : ℝ) (a : ℝ → ℝ) (u : ℝ) :
    transport σ τ a (τ*u) = a (σ*u) + (σ-τ)*u := by
  simp [transport,mul_div_cancel_left₀ _ ht.ne']

theorem transport_state {τ : ℝ} (ht : 0 < τ) (σ : ℝ) (a : ℝ → ℝ) (u : ℝ) :
    τ*u + transport σ τ a (τ*u) = σ*u + a (σ*u) := by
  rw [transport_eval ht]
  ring

theorem transport_admissible {σ τ : ℝ} {a b : ℝ → ℝ}
    (ht : 0 < τ) (ha : controlAdmissible σ a b) :
    controlAdmissible τ (transport σ τ a) b := by
  have hm := ha.1
  refine ⟨by unfold transport; fun_prop,ha.2.1,?_,?_⟩
  · simp only [transport_eval ht]
    have h₁ := (memLp_two_iff_integrable_sq
      (show Measurable (fun u => a (σ*u)) by fun_prop).aestronglyMeasurable).mpr ha.2.2.1
    have hu := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      integrable_sq_stdGauss
    exact (h₁.add (hu.const_mul (σ-τ))).integrable_sq
  · simp only [transport_state ht]
    exact ha.2.2.2

def energy (σ : ℝ) (a : ℝ → ℝ) := ∫ u, a (σ*u)^2 ∂stdGauss

theorem split_control {σ : ℝ} {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) (k : ℝ) :
    controlCost k σ a b = k * energy σ a +
      ∫ q : ℝ × ℝ, (σ*q.1 + a (σ*q.1) + b (σ*q.1 + a (σ*q.1) + q.2))^2 ∂stdGaussProd := by
  unfold controlCost energy
  erw [integral_add ((ha.2.2.1.comp_fst stdGauss).const_mul k) ha.2.2.2,
    integral_const_mul,integral_prod _ (ha.2.2.1.comp_fst stdGauss)]
  simp [stdGaussProd]

def modulus (K S : ℝ) := (1+K)*(S^2+1)+2*K

theorem energy_bound {k σ S : ℝ} {a b : ℝ → ℝ} (hk : 0 < k) (hs : 0 < σ)
    (hS : σ ≤ S) (ha : controlAdmissible σ a b)
    (hc : controlCost k σ a b ≤ controlMinCost k σ + k) : energy σ a ≤ S^2+1 := by
  rw [split_control ha,controlMinCost_eq_JStar] at hc
  have hu := JStar_le_zero_cost (σ := σ) hk.le
  have h := (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans hc
  apply le_of_mul_le_mul_left _ hk
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hS 2) hk.le]

theorem transport_energy {σ τ d : ℝ} {a b : ℝ → ℝ}
    (ht : 0 < τ) (ha : controlAdmissible σ a b) (hd : |σ-τ| ≤ d) (hu : d ≤ 1) :
    energy τ (transport σ τ a) ≤ (1+d)*energy σ a + 2*d := by
  have hp := le_trans (abs_nonneg _) hd
  have hi := (transport_admissible ht ha).2.2.1
  have h := integral_mono hi
    ((ha.2.2.1.const_mul (1+d)).add (integrable_sq_stdGauss.const_mul (2*d)))
    (by
      intro u
      dsimp only [Pi.add_apply]
      rw [transport_eval ht]
      have h1 : (σ-τ)^2 ≤ d := by nlinarith [abs_le.mp hd]
      have h2 : 2*(σ-τ)*a (σ*u)*u ≤ d*((a (σ*u))^2+u^2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hd).2) (sq_nonneg (a (σ*u)+u)),
          mul_nonneg (show 0 ≤ d+(σ-τ) by linarith [(abs_le.mp hd).1]) (sq_nonneg (a (σ*u)-u))]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg u)])
  erw [integral_add (ha.2.2.1.const_mul (1+d)) (integrable_sq_stdGauss.const_mul (2*d)),
    integral_const_mul, integral_const_mul,integral_sq_stdGauss,mul_one] at h
  exact h

theorem transport_bound {σ τ k l K S d : ℝ} {a b : ℝ → ℝ}
    (hk : 0 < k) (hl : 0 < l) (hs : 0 < σ) (ht : 0 < τ)
    (hS : σ ≤ S) (hK : l ≤ K) (hd : |σ-τ| ≤ d) (hu : d ≤ 1) (hw : l-k ≤ d)
    (ha : controlAdmissible σ a b) (hc : controlCost k σ a b ≤ controlMinCost k σ + k) :
    controlCost l τ (transport σ τ a) b ≤ controlCost k σ a b + d*modulus K S := by
  have he := energy_bound hk hs hS ha hc
  have hp := le_trans (abs_nonneg _) hd
  have h0 : 0 ≤ energy σ a := integral_nonneg (fun _ => sq_nonneg _)
  rw [split_control (transport_admissible ht ha),split_control ha]
  simp only [transport_state ht]
  have h1 := mul_le_mul_of_nonneg_left (transport_energy ht ha hd hu) hl.le
  have h2 := mul_le_mul_of_nonneg_right hw h0
  have h3 := mul_le_mul_of_nonneg_right hK (show 0 ≤ d*(energy σ a + 2) by positivity)
  have hpK := hl.trans_le hK
  have h4 := mul_le_mul_of_nonneg_left he (show 0 ≤ d*(1+K) by positivity)
  unfold modulus
  linarith only [h1,h2,h3,h4]

theorem value_transfer {σ τ k l K S d : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hs : 0 < σ) (ht : 0 < τ)
    (hS : σ ≤ S) (hK : l ≤ K) (hd : |σ-τ| ≤ d) (hu : d ≤ 1) (hw : l-k ≤ d) :
    controlMinCost l τ ≤ controlMinCost k σ + d*modulus K S := by
  obtain ⟨a,b,ha,ho,_⟩ := (optimal_strategies_and_cost hk hs).2.2.2.2.1
  have h := transport_bound hk hl hs ht hS hK hd hu hw ha (by linarith)
  rw [ho] at h
  apply le_trans _ h
  rw [controlMinCost_eq_JStar, controlCost_eq_witsCost]
  exact JStar_le_witsCost hl.le ((controlAdmissible_iff _ _ _).mp (transport_admissible ht ha))

end
end Witsenhausen.Numeric
