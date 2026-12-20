module

public import Witsenhausen.NormIdentity
public import Witsenhausen.OrderBounds

@[expose] public section


namespace Witsenhausen.Numeric

theorem amplification_ge (H S m : ℕ) :
    let b := denomFloor (H:ℝ) S
    b⁻¹ + K_bound (S:ℝ) m * b⁻¹ ^ 2 ≤ (amplification H S m : ℝ) := by
  have h : 0 < (b0 H S : ℝ) := by unfold b0; positivity
  have he := inv_anti₀ h (b0_le_denomFloor H S)
  have hK := one_le_K_bound (Nat.cast_nonneg (α := ℝ) S) m
  simp only [amplification, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
    normBound_cast]
  rw [one_div, div_eq_mul_inv, ← inv_pow]
  refine add_le_add he (mul_le_mul_of_nonneg_left ?_ (by linarith))

  exact pow_le_pow_left₀ (by unfold denomFloor; positivity) he 2

theorem order_transfer (H S W p : ℕ) (hw : 0 < W) :
    let m := order H S W p
    let l := digits H S W p m
    let K := K_bound (S:ℝ) m
    let b := denomFloor (H:ℝ) S
    64*((S:ℝ)+1)^2 ≤ (m:ℝ) ∧ 1 ≤ l ∧
    2*(W:ℝ)*(b⁻¹ + K*b⁻¹ ^ 2)*(2*((m:ℝ)+2)*(1/2:ℝ)^m + K*(2:ℝ)^(1-(l:ℤ))) <
      stageEta p := by
  let m := order H S W p
  let l := digits H S W p m
  let K := K_bound (S:ℝ) m
  let b := denomFloor (H:ℝ) S
  have hK : 1 ≤ K := one_le_K_bound (Nat.cast_nonneg _) m
  have hK' : 0 ≤ K := by linarith
  have e : (tolerance p : ℝ) = stageEta p := by
    unfold tolerance stageEta
    push_cast
    rw [zpow_neg, zpow_natCast]
    ring
  have he := (Rat.cast_lt (K := ℝ)).mpr (order_digits_error H S W p)
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
    Rat.cast_ofNat, normBound_cast, e] at he
  have err : 2*(W:ℝ)*(b⁻¹ + K*b⁻¹ ^ 2)*
      (2*((m:ℝ)+2)*(1/2:ℝ)^m + K*(2:ℝ)^(1-(l:ℤ))) < stageEta p := by
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast,
      div_pow, one_pow, ← mul_div_assoc, mul_one, ← mul_div_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (amplification_ge H S m) (by positivity)) (by positivity)) he
  refine ⟨by exact_mod_cast (order_spec H S W p).1, ?_, err⟩
  change 1 ≤ l
  by_contra! h
  have lz : l = 0 := by omega
  rw [lz, Nat.cast_zero, sub_zero, zpow_one] at err
  have hb : 1 ≤ b⁻¹ := by
    apply (one_le_inv₀ (Real.exp_pos _)).mpr
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h₁ : 1 ≤ 2*(W:ℝ)*(b⁻¹ + K*b⁻¹ ^ 2) := by
    have hW : (1:ℝ) ≤ W := by exact_mod_cast hw
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (le_add_of_le_of_nonneg hb (by positivity))
  have h₂ : 1 ≤ 2*((m:ℝ)+2)*(1/2:ℝ)^m + K*2 := by
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  have hη : stageEta p ≤ 1 := by
    rw [← e]
    unfold tolerance
    push_cast
    exact div_le_one_of_le₀ (by linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=p)])
      (by positivity)
  exact not_lt_of_ge (hη.trans (one_le_mul_of_one_le_of_one_le h₁ h₂)) err

end Witsenhausen.Numeric

