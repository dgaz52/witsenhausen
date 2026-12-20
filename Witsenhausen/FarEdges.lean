module
public import Witsenhausen.PotentialRaw
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
open Batch DP

noncomputable def okSum (n x y : ℕ) := fits n x && fits n y

theorem sum_spec {n x y : ℕ} (h : okSum n x y = true) {i : ℕ} (hi : i < n) :
    lane i (x+y) = lane i x + lane i y := by
  rw [okSum,Bool.and_eq_true] at h
  apply lane_add
  intro j hj
  have := fits_sound h.1 j (by omega)
  have := fits_sound h.2 j (by omega)
  omega

noncomputable def far (n prev effort fee bump dst cap marks : ℕ) : Bool :=
  let a := effort + fee
  let b := a + bump
  let c := b + laneRepL 1 n * prev
  okSum n effort fee && okSum n a bump && Nat.ble prev (2^63-1) &&
    fits n b && below n dst c && okSum n dst cap && okSum n c marks &&
    below n (dst+cap) (c+marks)

theorem far_sound {n prev effort fee bump dst cap marks : ℕ}
    (h : far n prev effort fee bump dst cap marks = true) {i : ℕ} (hi : i < n) :
    let cost := prev + lane i bump + (lane i effort + lane i fee)
    lane i dst ≤ cost ∧ (lane i marks = 0 → lane i dst + lane i cap ≤ cost) := by
  simp only [far,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨he,hb⟩,hp⟩,hf⟩,hd⟩,hc⟩,hm⟩,hy⟩
  have hv := Nat.le_of_ble_eq_true hp
  have hr (j : ℕ) (hj : j < n) : lane j (laneRepL 1 n * prev) = prev := by
    rw [← laneRepL_scalar (by omega : prev < 2^64),lane_laneRepL (by omega),ite_eq_left hj]
  have ha : lane i (effort+fee+bump+laneRepL 1 n * prev) =
      prev + lane i bump + (lane i effort + lane i fee) := by
    rw [lane_add i (fun j hj => by
      have := fits_sound hf j (by omega)
      rw [hr j (by omega)]
      omega),hr i hi,sum_spec hb hi,sum_spec he hi]
    omega
  have h1 := below_sound hd i hi
  have h2 := below_sound hy i hi
  rw [ha] at h1
  rw [sum_spec hc hi,sum_spec hm hi,ha] at h2
  exact ⟨h1,fun hz => by rw [hz,add_zero] at h2; exact h2⟩

def expand (r : ℕ) :=
  (r % 2^(64*28)) ||| ((r % 2^(64*269) / 2^(64*28)) <<< (64*400))

theorem lane_low_zero {n j : ℕ} (hj : n ≤ j) (x : ℕ) :
    lane j (x % 2^(64*n)) = 0 := by
  have h := Nat.mod_lt x (show 0 < 2^(64*n) by positivity)
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 64 hj)
  rw [lane,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (lt_of_lt_of_le h h'),Nat.zero_mod]

theorem lane_up (j n x : ℕ) :
    lane j (x <<< (64*n)) = if j < n then 0 else lane (j-n) x := by
  apply Nat.eq_of_testBit_eq
  intro b
  split
  · rw [testBit_lane,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases h : b < 64
    · simp [show ¬64*j+b ≥ 64*n by omega]
    · simp [h]
  · rw [testBit_lane,Nat.testBit_shiftLeft,testBit_lane]
    simp [show 64*j+b ≥ 64*n by omega,show 64*j+b-64*n = 64*(j-n)+b by omega]

theorem expand_eq (r t : ℕ) :
    lane t (expand r) = if window (t:ℤ) then lane (index t none) r else 0 := by
  rw [expand,lane_lor,lane_up]
  by_cases ht : t < 28
  · rw [Raw.low_lane ht,ite_eq_left (by omega : t < 400),Nat.or_zero,
      ite_eq_left (by unfold window;omega : window (t:ℤ))]
    simp only [index,ite_eq_left (by omega : (t:ℤ) ≤ 27),Int.toNat_natCast]
  rw [lane_low_zero (by omega : 28 ≤ t),Nat.zero_or]
  split
  · rw [ite_eq_right (by unfold window;omega : ¬window (t:ℤ))]
  · rw [← Nat.shiftRight_eq_div_pow]
    change lane (t-400) (cut _ 28) = _
    rw [lane_cut]
    split
    · rename_i hw
      unfold window at hw
      rw [Raw.low_lane (by omega : 28+(t-400)<269)]
      simp only [index,ite_eq_right (by omega : ¬(t:ℤ) ≤ 27)]
      rw [show ((t:ℤ)-400).toNat = t-400 by omega]
    · rename_i hw
      unfold window at hw
      exact lane_low_zero (by omega) _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
