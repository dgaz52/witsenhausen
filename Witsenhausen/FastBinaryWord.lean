module
public import Witsenhausen.FastBinaryShared
public import Witsenhausen.LayerFees
@[expose] public section

/-! Checked 640-bit records of the eight shared moments for each gap.
A single record table serves all source knots at the same layer. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
open Batch

def record (w j : ℕ) :=
  Nat.land (Nat.shiftRight w (Nat.mul j 640)) (2^640-1)

def ValidWord (i w : ℕ) : Prop := ∀ j < 651, record w j = shared i j

noncomputable def slice (i w start len : ℕ) :=
  Potential.batch (fun r => Nat.beq (record w (Nat.add start r))
    (shared i (Nat.add start r))) len

theorem slice_spec {i w start len : ℕ} (h : slice i w start len = true)
    (j : ℕ) (ha : start ≤ j) (hb : j < start+len) :
    record w j = shared i j := by
  unfold slice at h
  have e := Nat.eq_of_beq_eq_true (Potential.batch_spec h (by omega : j-start < len))
  simpa only [show Nat.add start (j-start) = j from Nat.add_sub_of_le ha] using e

def reuseFromWord (k i w j : ℕ) := recover k i j 8 (fieldAt (record w j))

theorem reuseFromWord_le {k i w : ℕ} (hk : k ≤ 40) (hi : i < 19) (hw : ValidWord i w)
    (j : ℕ) (hj : j < 651) : reuseFromWord k i w j ≤ binary18 (mass18 k) i j := by
  rw [reuseFromWord,hw j hj]
  exact reuse_le _ _ _ hk hi

noncomputable def feeCheck (k i w fee : ℕ) :=
  Potential.batch (fun t => Nat.ble (Tri.atWord t fee) (reuseFromWord k i w t)) 651 &&
    Nat.beq (Nat.shiftRight fee (64*651)) 0

theorem feeCheck_sound {k i w fee : ℕ} (hk : k ≤ 40) (hi : i < 19) (hw : ValidWord i w)
    (h : feeCheck k i w fee = true) (t : ℕ) (ht : t ≤ 923) :
    lane t fee ≤ (Potential.nodeData k).binary i t := by
  simp only [feeCheck,Bool.and_eq_true] at h
  by_cases he : t < 651
  · have r := Nat.le_of_ble_eq_true (Potential.batch_spec h.1 he)
    rw [Tri.atWord_eq] at r
    apply le_trans r
    change _ ≤ (charges k).binary i t
    simp only [charges,ite_eq_left ht,smallRows_eq]
    exact reuseFromWord_le hk hi hw t he
  · have z : cut fee 651 = 0 := Nat.eq_of_beq_eq_true h.2
    have e := lane_cut fee (t-651) 651
    rw [z,show 651+(t-651)=t by omega] at e
    rw [← e]
    simp [lane]

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
