module
public import Witsenhausen.NamedSolver
@[expose] public section

open MeasureTheory
namespace Witsenhausen.Numeric
noncomputable section

theorem code_transfer {k l σ τ K S d B H : ℝ} {c : ℕ → ℝ}
    (hk : 0 < k) (hl : 0 < l) (hs : 0 < σ) (ht : 0 < τ)
    (hS : σ ≤ S) (hK : l ≤ K) (hd : |σ-τ| ≤ d) (hu : d ≤ 1) (hw : l-k ≤ d)
    (hB : 0 ≤ B) (hc : c ∈ CodeCube)
    (hnear : M_val k σ B H c ≤ controlMinCost k σ + k) :
    M_val l τ B H c ≤ M_val k σ B H c + d*modulus K S := by
  let f := f_min k B H c
  let a := fun x => f x - x
  let b := fun y => -g_c B H c y
  have ha : controlAdmissible σ a b := by
    rw [controlAdmissible_iff]
    simp only [a,b,add_sub_cancel,neg_neg]
    exact admissible_f_min_g_c hk hB H σ hc
  have he : controlCost k σ a b = M_val k σ B H c := by
    rw [controlCost_eq_witsCost]
    simp only [a,b,add_sub_cancel,neg_neg]
    exact witsCost_f_min_g_c hk hB H σ hc
  have h := transport_bound hk hl hs ht hS hK hd hu hw ha (he.le.trans hnear)
  rw [he] at h
  apply le_trans _ h
  rw [split_control (transport_admissible ht ha)]
  have heq := split_control ha k
  simp only [transport_state ht]
  rw [he] at heq
  suffices M_val l τ B H c ≤ M_val k σ B H c +
      (l * energy τ (transport σ τ a) - k * energy σ a) by linarith
  have hai := (transport_admissible ht ha).2.2.1
  unfold M_val energy
  erw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hai.const_mul l) (ha.2.2.1.const_mul k),
    ← integral_add (integrable_m_c_stdGauss hk hB σ H hc)
      ((hai.const_mul l).sub (ha.2.2.1.const_mul k))]
  apply integral_mono (integrable_m_c_stdGauss hl hB τ H hc)
    ((integrable_m_c_stdGauss hk hB σ H hc).add
      ((hai.const_mul l).sub (ha.2.2.1.const_mul k)))
  intro u
  dsimp only [Pi.add_apply,Pi.sub_apply]
  rw [← Q_c_f_min_eq_m_c hk hB H hc,← Q_c_f_min_eq_m_c hl hB H hc,transport_eval ht]
  apply le_trans (f_min_isMinOn hl hB H hc (τ*u) (Set.mem_univ (f (σ*u))))
  unfold Q_c condLoss a f
  exact le_of_eq (by ring)
end
end Witsenhausen.Numeric
