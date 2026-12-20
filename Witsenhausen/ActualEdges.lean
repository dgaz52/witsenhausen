module
public import Witsenhausen.FastMass
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
open DP

theorem chain_step {k i prev target t fee : ℕ}
    (h : diagonal prev (effortColumn k (i+1)) target t fee = true)
    (hf : fee ≤ (charges k).binary (i+1) t)
    {a b : Symbol} (ha : a ≠ overflow) (hb : b ≠ overflow) (ht : spacing a b = t) :
    lane b.val target ≤ lane a.val prev + DP.common (nodeTables k) (i+1) a b := by
  have e := diagonal_sound h ha hb ht
  unfold DP.common
  rw [ite_eq_right (not_or_intro ha hb),ht,Int.toNat_natCast, ← add_assoc]
  exact e.trans (Nat.add_le_add (Nat.add_le_add_left (effortColumn_le k (i+1) b hb) _)
    (hf.trans ((charges_valid k).binary _ _)))


theorem packed_charge {k i t : ℕ} (hk : k ≤ 40) (hi : i < 19) (ht : t ≤ 923) :
    FastBinary.packed (fastMass k (i-1)) (fastMass k i) t ≤ (charges k).binary i t := by
  simp only [charges,ite_eq_left ht,smallRows_eq,fastMass_eq]
  exact FastBinary.packed_le (M:=mass18 k) (i:=i)
    (massWord_covers _ _ hk (by omega)) (massWord_covers _ _ hk hi) t

set_option maxRecDepth 8192 in
theorem calc_price : 29660633 ≤ FastBinary.packed (fastMass 0 0) (fastMass 0 1) 203 := by decide +kernel

theorem first_price : 29660633 ≤ (charges 0).binary 1 203 :=
  calc_price.trans (packed_charge (k:=0) (i:=1) (t:=203) (by decide) (by decide) (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem first_diagonal : diagonal (effortColumn 0 0) (effortColumn 0 1)
    (laneRepL 29660633 721) 203 29660633 = true := by decide +kernel

theorem first_chain (a b : Symbol) (ht : spacing a b = 203) :
    29660633 ≤ (nodeTables 0).effort 0 a + DP.common (nodeTables 0) 1 a b := by
  have ha : a ≠ overflow := by intro h; simp [spacing,h] at ht
  have hb : b ≠ overflow := by intro h; simp [spacing,h] at ht
  have hv : b.val < 721 := by
    have : b.val ≠ 721 := fun e => hb (Fin.ext e)
    omega
  have r := chain_step (i:=0) first_diagonal first_price ha hb ht
  rw [lane_laneRepL (by decide : 29660633 < 2^64),ite_eq_left hv] at r
  exact r.trans (Nat.add_le_add_right (effortColumn_le 0 0 a ha) _)

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
