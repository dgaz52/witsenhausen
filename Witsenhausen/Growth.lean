module

public import Witsenhausen.OrderBounds
public import Witsenhausen.CutoffBounds

@[expose] public section


namespace Witsenhausen.Numeric

private lemma nat_pow (n : ℕ) : (n:ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

theorem weight_bound (S j : ℕ) (hj : j ≤ 64*(S+1)^2) :
    weight j * (S:ℚ)^j ≤ 2^(2*(64*(S+1)^2)) := by
  by_cases h : j = 0
  · subst j; simp [weight]; exact one_le_pow₀ (by norm_num)
  let r := Nat.sqrt (j-1)+1
  have hr : 0 < r := Nat.succ_pos _
  have hr' : r ≤ 8*(S+1) := by
    apply Nat.succ_le_of_lt
    rw [Nat.sqrt_lt]
    nlinarith [show j-1 < j by omega]
  have hjr : j ≤ r*r := by
    have hx : j-1 < r*r := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
    omega
  let n := 4*S/r+1
  have hn : 4*S ≤ n*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _) |>.le
  have hn' : n*r ≤ 4*S+r := by
    unfold n; rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hnj : n*j ≤ 2*(64*(S+1)^2) := by
    calc
      _ ≤ n*(r*r) := Nat.mul_le_mul_left _ hjr
      _ ≤ (4*S+r)*r := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hn'
      _ ≤ (4*S+8*(S+1))*(8*(S+1)) := Nat.mul_le_mul (Nat.add_le_add_left hr' _) hr'
      _ ≤ _ := by nlinarith
  rw [weight, ite_eq_right h, ← mul_pow]
  have hb : (4:ℚ)/(r:ℚ)*S ≤ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  apply le_trans (pow_le_pow_left₀ (by positivity) (hb.trans (nat_pow n)) j)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hnj

def normExponent (S : ℕ) : ℕ := 5*(64*(S+1)^2)+12

set_option exponentiation.threshold 512 in
theorem norm_growth (S m : ℕ) (hm : 64*(S+1)^2 ≤ m) :
    normBound S m ≤ 2^normExponent S := by
  let a := 64*(S+1)^2
  apply le_trans (normBound_mono S a m le_rfl hm)
  have hsum : (∑ j ∈ Finset.range (a+1), ((j:ℚ)+1)^2 * weight j * (S:ℚ)^j)
      ≤ (2:ℚ)^(5*a+3) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (a+1), ((2:ℚ)^(a+1))^2 * 2^(2*a) := by
        apply Finset.sum_le_sum
        intro j hj
        have hja : j ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hc : (j:ℚ)+1 ≤ 2^(a+1) := by
          apply le_trans _ (nat_pow _)
          exact_mod_cast Nat.succ_le_succ hja
        rw [mul_assoc]
        have hw : 0 ≤ weight j := by unfold weight; split <;> positivity
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2) (weight_bound S j hja)
          (by positivity) (by positivity)
      _ = ((a+1:ℕ):ℚ) * (((2:ℚ)^(a+1))^2 * 2^(2*a)) := by simp
      _ ≤ 2^(a+1) * (((2:ℚ)^(a+1))^2 * 2^(2*a)) :=
        mul_le_mul_of_nonneg_right (nat_pow _) (by positivity)
      _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring
  have ht : tailK a ≤ (2:ℚ)^(5*a+6)+2 := by
    have hx : (a:ℚ)+3 ≤ 2^(a+3) := by exact_mod_cast nat_pow (a+3)
    unfold tailK
    apply le_trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    apply add_le_add_left
    apply le_trans (pow_le_pow_left₀ (by positivity) hx 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  change 1 + _ + tailK a ≤ (2:ℚ)^(5*a+12)
  rw [show 5*a+12=5*a+6+6 by omega, pow_add _ _ 6]
  have h₁ : (1:ℚ) ≤ 2^(5*a+6) := one_le_pow₀ (by norm_num)
  have h₂ : (2:ℚ)^(5*a+3) ≤ 2^(5*a+6) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end Witsenhausen.Numeric

namespace Witsenhausen.Numeric

def ampExponent (H S : ℕ) : ℕ := normExponent S + 2*H*(1+S)*2 + 1

theorem amp_growth (H S m : ℕ) (hm : 64*(S+1)^2 ≤ m) :
    amplification H S m ≤ 2^ampExponent H S := by
  let b := 2*H*(1+S)
  have h1 : (2:ℚ)^b ≤ 2^(normExponent S + b*2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : normBound S m * ((2:ℚ)^b)^2 ≤ 2^(normExponent S + b*2) := by
    rw [pow_add _ (normExponent S), pow_mul _ b 2]
    exact mul_le_mul_of_nonneg_right (norm_growth S m hm) (by positivity)
  unfold amplification b0
  simp only [div_eq_mul_inv, one_mul, inv_pow, inv_inv]
  change (2:ℚ)^b + normBound S m * ((2:ℚ)^b)^2 ≤ 2^(normExponent S + b*2+1)
  rw [pow_succ _ (normExponent S + b*2)]
  linarith

def factorExponent (H S W p : ℕ) : ℕ := W + ampExponent H S + p + 9

theorem factor_growth (H S W p m : ℕ) (hm : 64*(S+1)^2 ≤ m) :
    orderFactor H S W p m < 2^factorExponent H S W p := by
  unfold orderFactor tolerance
  rw [div_eq_mul_inv, one_div, inv_inv]
  have h : (8:ℚ)*W*amplification H S m ≤ 8*2^W*2^ampExponent H S := by
    exact (mul_le_mul_of_nonneg_left (amp_growth H S m hm) (by positivity : (0:ℚ) ≤ 8*W)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nat_pow W) (by norm_num)) (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ 32*2^p))
  unfold factorExponent
  rw [pow_add _ _ 9, pow_add _ _ p, pow_add _ W]
  have hx : (0:ℚ) < 2^W*2^ampExponent H S*2^p := by positivity
  linarith

def indexBudget (H S W p : ℕ) : ℕ :=
  64*(S+1)^2 + 2*factorExponent H S W p + normExponent S + 9

theorem index_bounds (H S W p : ℕ) :
    let m := order H S W p
    m + 1 ≤ indexBudget H S W p ∧ digits H S W p m ≤ indexBudget H S W p := by
  let m := order H S W p
  have hm := (order_spec H S W p).1
  have ha := (order_spec H S W p).2.1
  have hf := (depth_spec _ _).mpr (factor_growth H S W p _ le_rfl)
  have hl : digits H S W p m ≤ factorExponent H S W p + normExponent S := by
    rw [digits, depth_spec, pow_add]
    have hn : 0 < normBound S m := by
      unfold normBound tailK
      have hw (j : ℕ) : 0 ≤ weight j := by unfold weight; split <;> positivity
      have hs : 0 ≤ ∑ j ∈ Finset.range (m+1), ((j:ℚ)+1)^2 * weight j * (S:ℚ)^j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hw j)) (by positivity)
      positivity
    rw [mul_comm _ (normBound S m), mul_div_assoc, mul_comm (normBound S m)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (factor_growth H S W p m hm) hn)
          (mul_le_mul_of_nonneg_left (norm_growth S m hm) (by positivity))
  unfold indexBudget
  dsimp only
  unfold m at hl
  omega

end Witsenhausen.Numeric


namespace Witsenhausen.Numeric

def spaceConstant (k σ : ℚ) (B : ℕ) : ℕ :=
  (actionCutoff k σ B 2 + 2)^2 * (8*depth (ratio k σ B 0 1)+72)

theorem space_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p : ℕ) :
    let R := radius k σ B p
    let T := actionCutoff k σ B R
    (T+R+1)^2 ≤ spaceConstant k σ B * (p+1) := by
  let R := radius k σ B p
  have hR : 2 ≤ R := (radius_spec k σ hk hs B p).1
  obtain ⟨n, hn⟩ := (radius_spec k σ hk hs B p).2.1
  change R = n+n at hn
  have hx : R = 2*n := by omega
  have ht : actionCutoff k σ B R ≤ R * actionCutoff k σ B 2 := by
    conv_lhs => rw [hx]
    exact (cutoff_scale k σ hk hs B n (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  have ht' : actionCutoff k σ B R + R + 1 ≤ (actionCutoff k σ B 2 + 2) * R := by
    rw [add_mul, mul_comm (actionCutoff k σ B 2)]
    omega
  have hr : R^2 ≤ (8*depth (ratio k σ B 0 1)+72)*(p+1) := by
    apply le_trans (radius_growth k σ hk hs B p)
    nlinarith
  apply le_trans (Nat.pow_le_pow_left ht' 2)
  rw [mul_pow, spaceConstant, mul_assoc]
  exact Nat.mul_le_mul_left _ hr

def growthConstant (k σ : ℚ) (B H : ℕ) : ℕ :=
  (1030 + 8*H) * spaceConstant k σ B + 2*B + 69

theorem budget_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B H p : ℕ) :
    let R := radius k σ B p
    let T := actionCutoff k σ B R
    indexBudget H (T+R) (3*T+2*R+B+1) p ≤ growthConstant k σ B H * (p+1) := by
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  let S := T+R
  have hx : (S+1)^2 ≤ spaceConstant k σ B * (p+1) := space_growth k σ hk hs B p
  have hy : 1+S ≤ spaceConstant k σ B * (p+1) := by nlinarith
  have hz : 3*T+2*R+B+1 ≤ 3*(1+S)+B := by omega
  change indexBudget H S (3*T+2*R+B+1) p ≤ _
  unfold indexBudget factorExponent ampExponent normExponent growthConstant
  linarith [Nat.mul_le_mul_left (8*H) hy, Nat.zero_le (B*p), Nat.zero_le p]

/-- For fixed positive rational input the number of Taylor coefficients
and the bit depth both grow at most linearly in the precision. -/
theorem indices_linear (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p : ℕ, (params k σ p).m + 1 ≤ C*(p+1) ∧ (params k σ p).l ≤ C*(p+1) := by
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  refine ⟨growthConstant k σ B H, fun p => ?_⟩
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  have h := index_bounds H (T+R) (3*T+2*R+B+1) p
  have g := budget_growth k σ hk hs B H p
  exact ⟨h.1.trans g, h.2.trans g⟩

end Witsenhausen.Numeric

