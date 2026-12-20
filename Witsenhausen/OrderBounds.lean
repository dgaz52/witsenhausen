module

public import Witsenhausen.RationalCutoffs

@[expose] public section


/-! # Certified Taylor order and precision for rational stage parameters -/
namespace Witsenhausen.Numeric

theorem weight_geometric (S j : ℕ) (hj : 64*(S+1)^2 < j) :
    weight j * (S:ℚ)^j ≤ (1/2:ℚ)^j := by
  have hpos : 0 < j := by omega
  have hs : 8*S ≤ Nat.sqrt (j-1) := by
    rw [Nat.le_sqrt]
    have h : 64*(S+1)^2 ≤ j-1 := by omega
    nlinarith
  rw [weight, ite_eq_right hpos.ne', ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  have hs' : 8*(S:ℚ) ≤ Nat.sqrt (j-1) := by exact_mod_cast hs
  linarith

theorem normBound_step (S m : ℕ) (hm : 64*(S+1)^2 ≤ m) :
    normBound S (m+1) ≤ normBound S m := by
  have h := mul_le_mul_of_nonneg_left (weight_geometric S (m+1) (by omega))
    (sq_nonneg ((m:ℚ)+2))
  rw [div_pow, one_pow, ← mul_assoc, ← mul_div_assoc, mul_one] at h
  unfold normBound
  rw [Finset.sum_range_succ _ (m+1), tailK_step m, Nat.cast_add, Nat.cast_one,
    show (m:ℚ)+1+1=m+2 by ring]
  linarith

theorem normBound_mono (S a b : ℕ) (ha : 64*(S+1)^2 ≤ a) (hab : a ≤ b) :
    normBound S b ≤ normBound S a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (normBound_step S b (ha.trans hb)).trans ih

def orderFactor (H S W p n : ℕ) : ℚ :=
  8*(W:ℚ)*amplification H S n / tolerance p

theorem orderFactor_mono (H S W p a b : ℕ) (ha : 64*(S+1)^2 ≤ a) (hab : a ≤ b) :
    orderFactor H S W p b ≤ orderFactor H S W p a := by
  unfold orderFactor amplification
  apply div_le_div_of_nonneg_right _ (by unfold tolerance; positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (normBound_mono S a b ha hab) (sq_nonneg _))

theorem linear_pow_bound (n : ℕ) : 2*n+2 ≤ 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+2=n+2+1 by omega, pow_succ]
    omega

theorem order_cap (H S W p : ℕ) :
    let a := 64*(S+1)^2
    let d := depth (orderFactor H S W p a)
    let n := a + (2*d+8)
    orderFactor H S W p n * ((n:ℚ)+2) < 2^n := by
  let a := 64*(S+1)^2
  let d := depth (orderFactor H S W p a)
  let n := a + (2*d+8)
  have hf : orderFactor H S W p n < 2^d :=
    lt_of_le_of_lt (orderFactor_mono H S W p a n le_rfl (by omega))
      ((depth_spec _ _).mp le_rfl)
  have hn : n+2 ≤ 2^(a+d+8) := by
    have h := linear_pow_bound (a+d+6)
    rw [show a+d+6+2=a+d+8 by omega] at h
    omega
  have hq : (n:ℚ)+2 ≤ 2^(a+d+8) := by exact_mod_cast hn
  calc
    _ < (2:ℚ)^d * ((n:ℚ)+2) := mul_lt_mul_of_pos_right hf (by positivity)
    _ ≤ (2:ℚ)^d * 2^(a+d+8) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (2:ℚ)^n := by rw [← pow_add, show d+(a+d+8)=n by omega]

theorem order_spec (H S W p : ℕ) :
    let a := 64*(S+1)^2
    let m := order H S W p
    a ≤ m ∧ m ≤ a + (2*depth (orderFactor H S W p a)+8) ∧
    orderFactor H S W p m * ((m:ℚ)+2) < 2^m ∧
    (∀ i, a ≤ i → i < m → 2^i ≤ orderFactor H S W p i * ((i:ℚ)+2)) := by
  let a := 64*(S+1)^2
  let d := depth (orderFactor H S W p a)
  let test := fun n => decide (orderFactor H S W p n * ((n:ℚ)+2) < 2^n)
  obtain ⟨ha,hb,hc,hd⟩ := first_spec test a (2*d+8)
  exact ⟨ha,hb,of_decide_eq_true (hc (decide_eq_true (order_cap H S W p))),
    fun i hi him => le_of_not_gt (of_decide_eq_false (hd i hi him))⟩



theorem digits_spec (H S W p m l : ℕ) :
    digits H S W p m ≤ l ↔
      2 * (W:ℚ) * amplification H S m * (normBound S m * 2 / 2^l) < tolerance p / 2 := by
  rw [digits, depth_spec]
  have ht : 0 < tolerance p := by unfold tolerance; positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem order_digits_error (H S W p : ℕ) :
    let m := order H S W p
    let l := digits H S W p m
    2 * (W:ℚ) * amplification H S m *
      (2*((m:ℚ)+2)/2^m + normBound S m * 2 / 2^l) < tolerance p := by
  let m := order H S W p
  let l := digits H S W p m
  have h₁ : 2*(W:ℚ)*amplification H S m * (2*((m:ℚ)+2)/2^m) < tolerance p / 2 := by
    have h := (order_spec H S W p).2.2.1
    change 8*(W:ℚ)*amplification H S m / tolerance p * ((m:ℚ)+2) < 2^m at h
    have ht : 0 < tolerance p := by unfold tolerance; positivity
    field_simp at h ⊢
    linarith
  have h₂ := (digits_spec H S W p m l).mp le_rfl
  exact (mul_add _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))

end Witsenhausen.Numeric
