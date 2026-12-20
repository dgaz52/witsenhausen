module

public import Witsenhausen.RationalCutoffs

@[expose] public section


namespace Witsenhausen.Numeric

private theorem tailK_summable : Summable (fun n : ℕ => (tailK n : ℝ)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_sq_mul_half_pow.mul_left 11)
  · intro n
    unfold tailK
    positivity
  · intro n
    unfold tailK
    push_cast
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem tailK_cast (m : ℕ) :
    (tailK m : ℝ) =
      ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ)^2 * (1/2 : ℝ)^(j+m+1) := by
  let f := fun j : ℕ => (tailK (j+m) : ℝ)
  have hs : Summable f := (summable_nat_add_iff m).mpr tailK_summable
  have hs' : Summable (fun j => f (j+1)) := (summable_nat_add_iff 1).mpr hs
  have he (j : ℕ) : ((j + m + 2 : ℕ) : ℝ)^2 * (1/2 : ℝ)^(j+m+1) =
      f j - f (j+1) := by
    unfold f
    rw [show j+1+m=j+m+1 by omega, tailK_step (j+m)]
    push_cast
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    ring
  simp_rw [he]
  rw [hs.tsum_sub hs', hs.tsum_eq_zero_add]
  simp [f]

theorem normBound_cast (S m : ℕ) : (normBound S m : ℝ) = K_bound (S : ℝ) m := by
  simp only [normBound, K_bound, Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_pow, weight_cast, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, tailK_cast]

theorem b0_le_denomFloor (H S : ℕ) : (b0 H S : ℝ) ≤ denomFloor H S := by
  let n := H*(1+S)
  have he : Real.exp (n:ℝ) ≤ 4^n := by
    rw [← mul_one (n:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
  unfold b0 denomFloor
  rw [abs_of_nonneg (Nat.cast_nonneg _), neg_mul, Real.exp_neg, ← one_div,
    mul_assoc 2 H (1+S), Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, pow_mul]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  rw [show (2:ℝ)^2 = 4 by norm_num]
  simpa only [n, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using he

end Witsenhausen.Numeric
