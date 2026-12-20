module
public import Witsenhausen.CappedDP
public import Witsenhausen.RationalBenchmark
@[expose] public section

/-! The weighted benchmark only requires a one-sided discrete path
certificate. Each node may use a different predecessor budget. -/
open Real MeasureTheory
namespace Witsenhausen.ChainCertificate.Rational.Budget

def Valid (n : ℕ) (T : DP.Tables) :=
  ∀ s : ℕ → DP.Symbol, (∀ j < 18, 0 ≤ DP.spacing (s j) (s (j+1))) →
    n ≤ DP.pathCost T s 18

theorem kernel_bound {n : ℕ} {r : ℝ} {T : DP.Tables} (he : EffortBound r T)
    (hn : Valid n T) {s : ℕ → ℝ} (hs : Monotone s) :
    (n:ℝ) / 10^12 ≤
    (∑ i ∈ Finset.range 19, weight r i * (1/25 * (s i - source 0 i)^2 + (1/80)^2/100)) +
      ∫ z, interactions T (code s z) ∂phase := by
  refine le_trans ?_ (add_le_add (roundedEffort_bound r s) le_rfl)
  rw [← integral_add (roundedEffort_int r s) (interactions_int T s)]
  have hconst : (∫ _ : ℝ, (n:ℝ) / 10^12 ∂phase) = (n:ℝ) / 10^12 := by
    generalize (n:ℝ) / 10^12 = x
    simp
  rw [← hconst]
  apply integral_mono (integrable_const _) ((roundedEffort_int r s).add (interactions_int T s))
  intro z
  have h := hn (code s z) (code_feasible hs z)
  rw [DP.path_sum] at h
  have hc := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
    (show (0:ℝ) ≤ 10^12 by norm_num)
  rw [Nat.cast_add,add_div,Nat.cast_sum,Finset.sum_div] at hc
  exact hc.trans (add_le_add (Finset.sum_le_sum fun i hi =>
    he i (Finset.mem_range.mp hi) (code s z i)) le_rfl)

def clippedNode (n : ℕ) : ℚ := min 0.772 ((n:ℚ)/10^12)

theorem clippedNode_le {n : ℕ} {j : ℕ} {T : DP.Tables}
    (he : EffortBound (knot j) T) (hi : InteractionBound (knot j) T) (hn : Valid n T) :
    (clippedNode n:ℝ) ≤ nodeFloor j := by
  unfold clippedNode
  push_cast
  refine le_csInf ⟨0.772, Set.mem_insert _ _⟩ ?_
  rintro v (rfl | ⟨s,hs,rfl⟩)
  · exact min_le_left _ _
  apply le_trans (min_le_right _ _) (le_trans _ (le_max_right _ _))
  refine (kernel_bound he hn hs).trans ?_
  refine (add_le_add le_rfl (hi s hs)).trans_eq ?_
  unfold chainObjective allowance
  rw [← add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def reflected (T : ℕ → ℕ) (j : ℕ) := clippedNode (T ((40-j)+(j-40)))

def area (T : ℕ → ℕ) : ℚ :=
  let q : ℚ := 203/6400
  q/2*(∑ j ∈ Finset.range 80, (reflected T j + reflected T (j+1))) - 0.36*(203/80)*q^2/12

def lower (T : ℕ → ℕ) : ℚ :=
  max 0 (area T / (5*2.5066283) - (1/100+1/8)*(1/80)^2)

theorem lower_le (T : ℕ → ℕ)
    (hv : ∀ i ≤ 40, Valid (T i) (nodeTables i)) :
    (lower T:ℝ) ≤ controlMinCost (1/25) 5 := by
  have hnodes (i : ℕ) (hi : i ≤ 40) : (clippedNode (T i):ℝ) ≤ nodeFloor (40+i) :=
    clippedNode_le (nodeTables_valid i).1 (nodeTables_valid i).2 (hv i hi)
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


def sample (k : ℕ → ℕ) : Vector ℕ 41 :=
  Vector.ofFn fun i => DP.Capped.compute (k i.val) (nodeTables i.val)

def value (k : ℕ → ℕ) :=
  let a := sample k
  lower (fun i => if h : i < 41 then a[i] else 0)

theorem value_le (k : ℕ → ℕ) : (value k:ℝ) ≤ controlMinCost (1/25) 5 := by
  apply lower_le
  intro i hi
  have h : i < 41 := by omega
  simp only [dite_eq_left h,sample,Vector.getElem_ofFn]
  exact DP.Capped.compute_le (k i) (nodeTables i)

end Witsenhausen.ChainCertificate.Rational.Budget
