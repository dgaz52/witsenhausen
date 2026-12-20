module
public import Witsenhausen.SmallBenchmark
@[expose] public section

/- Adapted from chvatal-sankoff-certificates v6, CS31a/Lane.lean and
CS31aCert/KLane.lean, Apache-2.0. Selected 64-bit field lemmas with
a new comparison test for lower bounds. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch

noncomputable def laneRepL (v L : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.lor v (Nat.shiftLeft ih 64)) L

def lane (j x : ℕ) : ℕ := (x >>> (64 * j)) % 2 ^ 64

theorem testBit_lane (j x b : ℕ) : (lane j x).testBit b = (decide (b < 64) && x.testBit (64 * j + b)) := by
  unfold lane; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lane_lt (j x : ℕ) : lane j x < 2 ^ 64 := Nat.mod_lt _ (by positivity)

theorem testBit_lane_ge {j x b : ℕ} (hb : 64 ≤ b) : (lane j x).testBit b = false := by
  simp [testBit_lane, show ¬b < 64 by omega]

/-- Two numbers below `2^64` are equal if their bits below `64` are. -/
theorem eq_of_testBit_lt64 {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : ∀ i < 64, a.testBit i = b.testBit i) :
    a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem testBit_false_of_lt_two_pow {a w i : ℕ} (ha : a < 2 ^ w) (hi : w ≤ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi))

theorem lane_land (j x y : ℕ) : lane j (x &&& y) = lane j x &&& lane j y := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, Nat.testBit_and]; cases decide (b < 64) <;> simp

theorem lane_lor (j x y : ℕ) : lane j (x ||| y) = lane j x ||| lane j y := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, Nat.testBit_or]; cases decide (b < 64) <;> simp

theorem lane_xor (j x y : ℕ) : lane j (x ^^^ y) = lane j x ^^^ lane j y := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, Nat.testBit_xor]; cases decide (b < 64) <;> simp

theorem lane_of_lt {x : ℕ} (hx : x < 2 ^ 64) : lane 0 x = x := by
  unfold lane; rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt hx]

theorem lane_succ_of_lt {x : ℕ} (j : ℕ) (hx : x < 2 ^ 64) : lane (j + 1) x = 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, Nat.zero_testBit]
  rw [testBit_false_of_lt_two_pow hx (by omega)]; simp

theorem lane_shiftLeft64 (j y : ℕ) : lane (j + 1) (y <<< 64) = lane j y := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, Nat.testBit_shiftLeft]
  by_cases hb : b < 64
  · simp [hb, show 64 * (j + 1) + b ≥ 64 by omega, show 64 * (j + 1) + b - 64 = 64 * j + b by omega]
  · simp [hb]

theorem lane_zero_shiftLeft64 (y : ℕ) : lane 0 (y <<< 64) = 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hb : b < 64 <;> simp [hb]

theorem laneRepL_succ (v L : ℕ) : laneRepL v (L + 1) = v ||| (laneRepL v L <<< 64) := rfl

theorem lane_laneRepL {v : ℕ} (hv : v < 2 ^ 64) : ∀ L j, lane j (laneRepL v L) = if j < L then v else 0
  | 0, j => by simp [laneRepL, lane]
  | L + 1, 0 => by
    rw [laneRepL_succ, lane_lor, lane_of_lt hv, lane_zero_shiftLeft64]; simp
  | L + 1, j + 1 => by
    rw [laneRepL_succ, lane_lor, lane_succ_of_lt j hv, lane_shiftLeft64, lane_laneRepL hv L j]
    simp

theorem mod_pow_succ_lane (j x : ℕ) : x % 2 ^ (64 * (j + 1)) = x % 2 ^ (64 * j) + 2 ^ (64 * j) * lane j x := by
  rw [show 64 * (j + 1) = 64 * j + 64 by ring, Nat.pow_add, Nat.mod_mul, lane, Nat.shiftRight_eq_div_pow]

theorem low_add_lt {x y : ℕ} : ∀ j, (∀ i < j, lane i x + lane i y < 2 ^ 64) →
    x % 2 ^ (64 * j) + y % 2 ^ (64 * j) < 2 ^ (64 * j)
  | 0, _ => by simp [Nat.mod_one]
  | j + 1, h => by
    have ih := low_add_lt j (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [mod_pow_succ_lane, mod_pow_succ_lane]
    calc x % 2 ^ (64 * j) + 2 ^ (64 * j) * lane j x + (y % 2 ^ (64 * j) + 2 ^ (64 * j) * lane j y)
        = (x % 2 ^ (64 * j) + y % 2 ^ (64 * j)) + 2 ^ (64 * j) * (lane j x + lane j y) := by ring
      _ < 2 ^ (64 * j) + 2 ^ (64 * j) * (lane j x + lane j y) := by omega
      _ ≤ 2 ^ (64 * j) + 2 ^ (64 * j) * (2 ^ 64 - 1) := by
          have : lane j x + lane j y ≤ 2 ^ 64 - 1 := by omega
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
      _ = 2 ^ (64 * (j + 1)) := by
          rw [show 64 * (j + 1) = 64 * j + 64 by ring, Nat.pow_add]
          have : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow
          rw [Nat.mul_sub, Nat.mul_one]
          have : 2 ^ (64 * j) ≤ 2 ^ (64 * j) * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by positivity)
          omega

/-- An addition without carry out of the lanes `0 … j` adds lane `j`. -/
theorem lane_add {x y : ℕ} (j : ℕ) (h : ∀ i ≤ j, lane i x + lane i y < 2 ^ 64) :
    lane j (x + y) = lane j x + lane j y := by
  have hlow := low_add_lt (x := x) (y := y) j (fun i hi => h i (by omega))
  have hx := Nat.mod_add_div x (2 ^ (64 * j))
  have hy := Nat.mod_add_div y (2 ^ (64 * j))
  have hsum : (x + y) / 2 ^ (64 * j) = x / 2 ^ (64 * j) + y / 2 ^ (64 * j) := by
    have : x + y = (x % 2 ^ (64 * j) + y % 2 ^ (64 * j)) + 2 ^ (64 * j) * (x / 2 ^ (64 * j) + y / 2 ^ (64 * j)) := by
      linarith
    rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  simp only [lane, Nat.shiftRight_eq_div_pow] at h ⊢
  rw [hsum, Nat.add_mod]
  exact Nat.mod_eq_of_lt (by have := h j le_rfl; simpa using this)


noncomputable def fits (n x : ℕ) : Bool :=
  Nat.beq (Nat.land x (laneRepL (2^63) n)) 0

theorem fits_sound {n x : ℕ} (h : fits n x = true) (j : ℕ) (hj : j < n) :
    lane j x < 2^63 := by
  have he : x &&& laneRepL (2^63) n = 0 := Nat.eq_of_beq_eq_true h
  have e := congrArg (lane j) he
  rw [lane_land,lane_laneRepL (by decide : 2^63 < 2^64),ite_eq_left hj,show lane j 0 = 0 by simp [lane]] at e
  have z := congrArg (fun a : ℕ => a.testBit 63) e
  change (lane j x &&& 2^63).testBit 63 = false at z
  rw [Nat.testBit_and,Nat.testBit_two_pow] at z
  simp at z
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases e : i = 63
  · subst i; exact z
  · exact testBit_lane_ge (by omega)

noncomputable def below (n x y : ℕ) : Bool :=
  fits n x && Nat.ble x y && fits n (Nat.sub y x)

theorem below_sound {n x y : ℕ} (h : below n x y = true) (j : ℕ) (hj : j < n) :
    lane j x ≤ lane j y := by
  simp only [below,Bool.and_eq_true] at h
  have le := Nat.le_of_ble_eq_true h.1.2
  have e := lane_add (x := x) (y := y-x) j (fun i hi => by
    have := fits_sound h.1.1 i (by omega)
    have he : lane i (y-x) < 2^63 := fits_sound h.2 i (by omega)
    omega)
  rw [Nat.add_sub_of_le le] at e
  omega


open DP DP.Grouped

noncomputable def checkQueries (n y base : ℕ) (bins costs : Bin → ℕ) : Bool :=
  below n y base && (List.finRange 8).all fun i =>
    fits n (bins i) && fits n (costs i) && below n y (bins i + costs i)

theorem query_bounds {n y base : ℕ} {bins costs : Bin → ℕ}
    (ok : checkQueries n y base bins costs = true)
    {j : ℕ} (hj : j < n) (a : Acc) (f : Bin → ℕ)
    (hb : lane j base ≤ a.free)
    (hc : ∀ i : Bin, lane j (bins i) ≤ a.bins[i.val])
    (hf : ∀ i : Bin, lane j (costs i) ≤ f i) :
    lane j y ≤ query a f := by
  rw [query_spec]
  rw [checkQueries,Bool.and_eq_true] at ok
  refine ⟨(below_sound ok.1 j hj).trans hb,fun i => ?_⟩
  have t := List.all_eq_true.mp ok.2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at t
  have h := below_sound t.2 j hj
  rw [lane_add j (fun r hr => by
    have := fits_sound t.1.1 r (by omega)
    have := fits_sound t.1.2 r (by omega)
    omega)] at h
  exact h.trans (Nat.add_le_add (hc i) (hf i))

set_option maxRecDepth 4096 in
theorem width_check : checkQueries 722 (laneRepL 800000000000 722)
    (laneRepL 800000000003 722) (fun _ => laneRepL 799999999999 722)
    (fun _ => laneRepL 1 722) = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
