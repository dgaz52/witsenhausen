module
public import Witsenhausen.EffortRows
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Effort

def Below (i : ℕ) := rowNum i 9 * 10^20 < (rowLimit i:ℤ) * rowDen i

private theorem cost_bound (i : ℕ) (hi : i < 7) (h : Below i) :
    firstCost (7+i) < (rowLimit i:ℚ) / 10^20 := by
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [cost_row i hi,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  have he : 0 < rowDen i := Nat.mul_pos (common_pos i hi) (den_pos 8 200)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold Below at h
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem check0 : Below 0 := by unfold Below; decide +kernel

set_option maxHeartbeats 2000000 in
theorem check1 : Below 1 := by unfold Below; decide +kernel

set_option maxHeartbeats 2000000 in
theorem check2 : Below 2 := by unfold Below; decide +kernel

set_option maxHeartbeats 2000000 in
theorem check3 : Below 3 := by unfold Below; decide +kernel

set_option maxHeartbeats 2000000 in
theorem check4 : Below 4 := by unfold Below; decide +kernel

set_option maxHeartbeats 2000000 in
theorem check5 : Below 5 := by unfold Below; decide +kernel

set_option maxHeartbeats 2000000 in
theorem check6 : Below 6 := by unfold Below; decide +kernel

theorem check_all (i : ℕ) (hi : i < 7) : Below i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6

theorem effort_bound :
    2 * (∑ i ∈ Finset.range 7, firstCost (7+i)) < 13483541076156752618 / 10^20 := by
  have he : 2 * (∑ i ∈ Finset.range 7, (rowLimit i:ℚ)/10^20) =
      13483541076156752618 / 10^20 := by
    norm_num [Finset.sum_range_succ,rowLimit]
  rw [← he]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Finset.sum_lt_sum_of_nonempty (by simp) fun i hi =>
    cost_bound i (Finset.mem_range.mp hi) (check_all i (Finset.mem_range.mp hi))

theorem remaining_bound :
    controlMinCost (1/25) 5 <
      (13483541076156752618/10^20 : ℝ) +
      2 * ((∑ i ∈ Finset.range 7, secondCost (7+i) : ℚ):ℝ) + 4/10^12 := by
  apply reflected_upper.trans_lt
  unfold halfBound positiveCost
  rw [Finset.sum_add_distrib,mul_add]
  have h := (Rat.cast_lt (K := ℝ)).mpr effort_bound
  push_cast at h ⊢
  linarith

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Effort
