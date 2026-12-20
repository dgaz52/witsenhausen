module
public import Witsenhausen.PackedGaussian
@[expose] public section

/-! Each source row at any knot is compared to the same row at knot zero.
Subtracting four units at the reference knot absorbs the rounding error of a
second multiplication even when the source weight falls to one quarter. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
open Batch

def weight (k i : ℕ) := lane (gap (k+i*80) 720) wordW

def ordered (k i : ℕ) : Bool :=
  decide (0 < weight 0 i ∧ weight 0 i ≤ 4*weight k i ∧ weight k i ≤ 4*weight 0 i ∧
    weight k i * weight 0 (i-1) ≤ weight k (i-1) * weight 0 i)

private theorem ordered_check :
    (List.range 41).all (fun k => (List.range 19).all (ordered k)) = true := by
  decide +kernel

theorem weight_spec (k i : ℕ) (hk : k ≤ 40) (hi : i < 19) :
    0 < weight 0 i ∧ weight 0 i ≤ 4*weight k i ∧ weight k i ≤ 4*weight 0 i ∧
    weight k i * weight 0 (i-1) ≤ weight k (i-1) * weight 0 i := by
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ordered_check k
    (List.mem_range.mpr (by omega))) i (List.mem_range.mpr hi))

private theorem high_cross (g p q : ℕ) : high g p * q ≤ (high g q + 1) * p := by
  have ha := Nat.mul_le_mul_right q (Nat.div_mul_le_self (g*p) (2^64))
  have hb := Nat.mul_le_mul_right p (Nat.le_of_lt (Nat.lt_mul_div_succ (g*q) (by decide : 0 < 2^64)))
  rw [mul_right_comm] at ha
  rw [mul_right_comm g q p, Nat.mul_comm (2^64), mul_right_comm (_+1)] at hb
  unfold high
  omega

def Relative (x p q : ℕ) (u : FixedMass) :=
  x*p ≤ u.1*q ∧ u.2*q ≤ x*p+4096*q ∧ 0 < u.2

theorem high_relative (g p q : ℕ) (m : FixedMass) (hl : q ≤ 4*p) (hu : p ≤ 4*q)
    (h : high g p ≤ m.1 ∧ 0 < m.2 ∧ m.2 ≤ high g p + 2048) :
    Relative (high g q - 4) p q m := by
  have ha := high_cross g q p
  have hb := high_cross g p q
  have he := Nat.mul_le_mul_right q h.1
  have hf := Nat.mul_le_mul_right q h.2.2
  rw [add_mul,one_mul] at ha hb
  rw [add_mul] at hf
  unfold Relative
  rw [Nat.sub_mul]
  exact ⟨by omega, by omega, h.2.1⟩

noncomputable def reference (i v : ℕ) := lane v (massWord 0 i) - 4

theorem reference_spec (k i v : ℕ) (hk : k ≤ 40) (hi : i < 19) (hv : v < 1883) :
    Relative (reference i v) (weight k i) (weight 0 i) (mass18 k i v) := by
  have h := massWord_ok k i hk hi v hv
  rw [massWord,column_spec _ hv (lane_lt _ _)] at h
  have hw := weight_spec k i hk hi
  rw [reference,massWord,column_spec _ hv (lane_lt _ _)]
  exact high_relative _ _ _ _ hw.2.1 hw.2.2.1 h

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
