module

public import Witsenhausen.CappedBenchmark

@[expose] public section

/-! Tolerance for nodewise certification. The strict decimal comparison
survives a deficit of 220000 integer units at every one of the 41 nodes.
No numerical values of the capped recurrence are assumed in the arithmetic
check. -/
namespace Witsenhausen.ChainCertificate.Rational.Budget

def Close (T : ℕ → ℕ) : Prop := ∀ i ≤ 40, nodeValue (40+i) ≤ T i + 220000

theorem close_node {T : ℕ → ℕ} (h : Close T) (j : ℕ) (hj : j ≤ 80) :
    ordinate j ≤ (reflected T j : ℝ) + 0.00000022 := by
  let i := (40-j)+(j-40)
  have he : nodeValue (40+i) = nodeValue j := by
    unfold nodeValue
    rw [show (40-(40+i))+(40+i-40) = (40-j)+(j-40) by unfold i; omega]
  have hu := h i (by unfold i; omega)
  rw [he] at hu
  have hr : (nodeValue j:ℝ) ≤ T i + 220000 := by exact_mod_cast hu
  change ordinate j ≤ (clippedNode (T i):ℝ) + _
  unfold clippedNode
  push_cast
  rw [← min_add_add_right]
  apply le_min
  · linarith [ordinate_le j]
  · unfold ordinate
    linarith only [hr]

theorem close_sum {T : ℕ → ℕ} (h : Close T) :
    (123457059653380:ℝ)/10^12 ≤
      (∑ j ∈ Finset.range 80, ((reflected T j:ℝ) + (reflected T (j+1):ℝ))) +
      80*0.00000044 := by
  have hu := Finset.sum_le_sum (s := Finset.range 80) fun j hj =>
    add_le_add (close_node h j (le_of_lt (Finset.mem_range.mp hj)))
      (close_node h (j+1) (Finset.mem_range.mp hj))
  rw [ordinate_sum,doubledSum_check] at hu
  push_cast at hu
  refine hu.trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

theorem close_decimal {T : ℕ → ℕ} (h : Close T) : 0.1561947 < (lower T:ℝ) := by
  unfold lower
  push_cast
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  unfold area
  dsimp only
  push_cast
  have hc := close_sum h
  norm_num at hc ⊢
  linarith only [hc]

theorem lower_of_close {T : ℕ → ℕ} (h : Close T)
    (hv : ∀ i ≤ 40, Valid (T i) (nodeTables i)) :
    0.1561947 < controlMinCost (1/25) 5 :=
  (close_decimal h).trans_le (lower_le T hv)

theorem lower_of_capped (k : ℕ → ℕ)
    (h : ∀ i ≤ 40, nodeValue (40+i) ≤ DP.Capped.compute (k i) (nodeTables i) + 220000) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_close (T:=fun i => DP.Capped.compute (k i) (nodeTables i)) h
    (fun i _ => DP.Capped.compute_le (k i) (nodeTables i))

end Witsenhausen.ChainCertificate.Rational.Budget
