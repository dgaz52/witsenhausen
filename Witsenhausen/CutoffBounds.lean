module

public import Witsenhausen.RationalCutoffs

@[expose] public section

namespace Witsenhausen.Numeric

theorem scaled_lt (a q : ℚ) (ha : 0 ≤ a) (hq : 0 ≤ q) (t : ℕ) :
    (a.num.toNat + Nat.sqrt ((q*a.den^2).floor.toNat)) / a.den + 1 ≤ t ↔
    a < t ∧ q < ((t:ℚ)-a)^2 := by
  have hd : (0:ℚ) < a.den := by exact_mod_cast a.den_pos
  have hn : 0 ≤ a.num := Rat.num_nonneg.mpr ha
  have he : ((a.num.toNat:ℕ):ℚ) = a * a.den := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact (Rat.mul_den_eq_num a).symm
  let b := (q*a.den^2).floor.toNat
  have hb : 0 ≤ (q*a.den^2).floor := by
    change 0 ≤ ⌊q*a.den^2⌋
    rw [Int.le_floor, Int.cast_zero]
    positivity
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul a.den_pos]
  by_cases h : a.num.toNat < t*a.den
  · have ht : a < t := by
      apply (mul_lt_mul_iff_left₀ hd).mp
      rw [← he]; exact_mod_cast h
    rw [and_iff_right ht, add_comm, ← Nat.lt_sub_iff_add_lt, Nat.sqrt_lt]
    let r := t*a.den - a.num.toNat
    have hh : b < r*r ↔ (q*a.den^2).floor < ((r*r:ℕ):ℤ) := by
      unfold b; omega
    rw [hh]
    change ⌊q*a.den^2⌋ < ((r*r:ℕ):ℤ) ↔ _
    rw [Int.floor_lt, Int.cast_natCast, Nat.cast_mul]
    have hr : (r:ℚ) = ((t:ℚ)-a)*a.den := by
      unfold r; rw [Nat.cast_sub h.le, Nat.cast_mul, he, sub_mul]
    rw [hr, ← sq, mul_pow, mul_lt_mul_iff_left₀ (by positivity : (0:ℚ) < (a.den:ℚ)^2)]
  · have ht : ¬ a < t := by
      intro hh
      have he' := mul_lt_mul_of_pos_right hh hd
      rw [← he] at he'
      exact h (by exact_mod_cast he')
    simp only [ht, false_and, iff_false]
    omega

theorem cutoff_le (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B R t : ℕ) :
    actionCutoff k σ B R ≤ t ↔
      2*σ*R+1 < t ∧ (riskBound B:ℚ)/k < ((t:ℚ)-(2*σ*R+1))^2 :=
  scaled_lt _ _ (by positivity) (by positivity) _

theorem cutoff_scale (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B n : ℕ) (hn : 1 ≤ n) :
    actionCutoff k σ B (2*n) ≤ n*actionCutoff k σ B 2 := by
  let t := actionCutoff k σ B 2
  have ⟨ht,hq⟩ := (cutoff_le k σ hk hs B 2 t).mp le_rfl
  apply (cutoff_le k σ hk hs B (2*n) (n*t)).mpr
  push_cast at *
  have hn' : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  have h : (t:ℚ)-(2*σ*2+1) ≤ n*t-(2*σ*(2*n)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (t:ℚ)-2*σ*2 by linarith)]
  exact ⟨by linarith, hq.trans_le (pow_le_pow_left₀ (by linarith) h 2)⟩
end Witsenhausen.Numeric

namespace Witsenhausen.Numeric

def ratio (k σ : ℚ) (B p n : ℕ) : ℚ :=
  tailFactor k σ B (actionCutoff k σ B (2*n)) / tolerance p

theorem ratio_scale (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p n : ℕ) (hn : 1 ≤ n) :
    ratio k σ B p n ≤ (n:ℚ)^2 * ratio k σ B p 1 := by
  have h := cutoff_scale k σ hk hs B n hn
  have hn' : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  unfold ratio
  rw [← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (by unfold tolerance; positivity)
  have ht : (actionCutoff k σ B (2*n):ℚ)^2 ≤ ((n:ℚ)*actionCutoff k σ B 2)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _
  have hy := mul_le_mul_of_nonneg_right (one_le_pow₀ hn' (n := 2))
    (show (0:ℚ) ≤ 3*k*σ^2+2*riskBound B+6*(B:ℚ)^2+36 by positivity)
  unfold tailFactor
  linarith

theorem radius_pass (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p n : ℕ)
    (hn : 1 ≤ n) (h : depth (ratio k σ B p 1) + 2*n ≤ n^2) :
    ratio k σ B p n < 2^(n^2) := by
  have h1 := (depth_spec (ratio k σ B p 1) _).mp le_rfl
  have h2 : (n:ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  calc
    _ ≤ _ := ratio_scale k σ hk hs B p n hn
    _ < (n:ℚ)^2 * 2^depth (ratio k σ B p 1) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    _ ≤ ((2:ℚ)^n)^2 * 2^depth (ratio k σ B p 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem radius_spec (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p : ℕ) :
    let R := radius k σ B p
    2 ≤ R ∧ Even R ∧
      tailFactor k σ B (actionCutoff k σ B R) / 2^(R^2 / 4) < tolerance p ∧
      (∀ n, 1 ≤ n → 2*n < R → 2^(n^2) ≤ ratio k σ B p n) ∧
      R^2 ≤ 8*depth (ratio k σ B p 1)+72 := by
  let d := depth (ratio k σ B p 1)
  let test := fun n => decide (ratio k σ B p n < 2^(n^2))
  let x := first test 1 (d+2)
  obtain ⟨hx,_,hpass,hmin⟩ := first_spec test 1 (d+2)
  have hgood : ratio k σ B p x < 2^(x^2) := by
    exact of_decide_eq_true (hpass (decide_eq_true (radius_pass k σ hk hs B p _
      (by omega) (show d + 2*(1+(d+2)) ≤ (1+(d+2))^2 by nlinarith))))
  have hbad (n : ℕ) (hn : 1 ≤ n) (hlt : n < x) : 2^(n^2) ≤ ratio k σ B p n :=
    le_of_not_gt (of_decide_eq_false (hmin n hn hlt))
  change 2 ≤ 2*x ∧ Even (2*x) ∧ _ ∧ (∀ n, 1 ≤ n → 2*n < 2*x → _) ∧ (2*x)^2 ≤ 8*d+72
  refine ⟨by omega, even_two_mul _, ?_, fun n hn hlt => hbad n hn (by omega), ?_⟩
  · change tailFactor k σ B (actionCutoff k σ B (2*x)) / 2^((2*x)^2 / 4) < tolerance p
    rw [show (2*x)^2 / 4 = x^2 by rw [mul_pow]; omega]
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_comm (tolerance p)]
    exact (div_lt_iff₀ (by unfold tolerance; positivity : 0 < tolerance p)).mp hgood
  · by_cases h : x ≤ 1
    · nlinarith
    let y := x-1
    have hy : 1 ≤ y := by omega
    have hy' : y^2 < d + 2*y := by
      by_contra! hc
      exact (not_lt.mpr (hbad y hy (by omega))) (radius_pass k σ hk hs B p y hy hc)
    rw [show x = y+1 by omega]
    nlinarith [sq_nonneg ((y:ℤ)-3)]

end Witsenhausen.Numeric


namespace Witsenhausen.Numeric

theorem radius_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p : ℕ) :
    (radius k σ B p)^2 ≤ 8*p + (8*depth (ratio k σ B 0 1)+72) := by
  have hr := (radius_spec k σ hk hs B p).2.2.2.2
  have hf : ratio k σ B p 1 = ratio k σ B 0 1 * 2^p := by
    unfold ratio tolerance
    simp only [pow_zero, div_eq_mul_inv, one_mul, inv_inv, mul_one, mul_assoc]
  have hd : depth (ratio k σ B p 1) ≤ depth (ratio k σ B 0 1) + p := by
    rw [depth_spec, hf, pow_add]
    exact mul_lt_mul_of_pos_right ((depth_spec _ _).mp le_rfl) (by positivity)
  omega

end Witsenhausen.Numeric

