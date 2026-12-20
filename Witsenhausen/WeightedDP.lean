module
public import Witsenhausen.TripleAssembly
@[expose] public section

/-! A rational lower bound which does not assume any values for the
finite minima. Symmetry reduces 81 ordinates to 41 computations. -/
open Real
namespace Witsenhausen.ChainCertificate.Rational

def clippedNode (T : DP.Tables) : ℚ := min 0.772 ((DP.result T:ℚ)/10^12)

theorem clippedNode_le {j : ℕ} {T : DP.Tables}
    (he : EffortBound (knot j) T) (hi : InteractionBound (knot j) T) :
    (clippedNode T:ℝ) ≤ nodeFloor j := by
  unfold clippedNode
  push_cast
  refine le_csInf ⟨0.772, Set.mem_insert _ _⟩ ?_
  rintro v (rfl | ⟨s,hs,rfl⟩)
  · exact min_le_left _ _
  apply le_trans (min_le_right _ _) (le_trans _ (le_max_right _ _))
  refine (result_bound he hs).trans ?_
  refine (add_le_add le_rfl (hi s hs)).trans_eq ?_
  unfold chainObjective allowance
  rw [← add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def reflected (T : ℕ → DP.Tables) (j : ℕ) := clippedNode (T ((40-j)+(j-40)))

def area (T : ℕ → DP.Tables) : ℚ :=
  let q : ℚ := 203/6400
  q/2*(∑ j ∈ Finset.range 80, (reflected T j + reflected T (j+1))) - 0.36*(203/80)*q^2/12

def lower (T : ℕ → DP.Tables) : ℚ :=
  max 0 (area T / (5*2.5066283) - (1/100+1/8)*(1/80)^2)

theorem lower_le (T : ℕ → DP.Tables)
    (hv : ∀ i ≤ 40, EffortBound (knot (40+i)) (T i) ∧ InteractionBound (knot (40+i)) (T i)) :
    (lower T:ℝ) ≤ controlMinCost (1/25) 5 := by
  have hnodes (i : ℕ) (hi : i ≤ 40) : (clippedNode (T i):ℝ) ≤ nodeFloor (40+i) :=
    clippedNode_le (hv i hi).1 (hv i hi).2
  have hall (j : ℕ) (hj : j ≤ 80) : (reflected T j:ℝ) ≤ nodeFloor j := by
    unfold reflected
    have h := hnodes ((40-j)+(j-40)) (by omega)
    rcases le_total j 40 with hj'|hj'
    · rwa [show 40+(40-j+(j-40)) = 80-j by omega, nodeFloor_reflection hj] at h
    · rwa [show 40+(40-j+(j-40)) = j by omega] at h
  have hl : (area T:ℝ)/(5*√(2*π)) - allowance ≤ controlMinCost (1/25) 5 := by
    unfold area
    dsimp only
    push_cast
    exact weighted_lower _ hall
  have hp : 0 ≤ controlMinCost (1/25) 5 := by
    rw [controlMinCost_eq_JStar]
    exact JStar_nonneg (by norm_num)
  have hpi : √(2*π) ≤ 2.5066283 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  unfold lower
  push_cast
  apply max_le hp
  by_cases hn : 0 ≤ (area T:ℝ)
  · apply le_trans _ hl
    exact sub_le_sub (div_le_div_of_nonneg_left hn (by positivity)
      (mul_le_mul_of_nonneg_left hpi (by norm_num))) le_rfl
  · have hneg := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn)
      (by norm_num : (0:ℝ) ≤ 5*2.5066283)
    linarith

end Witsenhausen.ChainCertificate.Rational
