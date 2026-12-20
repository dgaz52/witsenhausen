module
public import Witsenhausen.FarLayer
public import Witsenhausen.PackedTriple
public import Witsenhausen.FastBinaryMask
public import Witsenhausen.ActualEdges
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
open DP Batch

noncomputable def batch (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j t => t && f j) n

theorem batch_spec {f : ℕ → Bool} {n : ℕ} (h : batch f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (batch f n && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.2
    exact ih h.1 (by omega)

noncomputable def feeCheck (k i fee : ℕ) :=
  let a := fastMass k (i-1)
  let b := fastMass k i
  batch (fun t => Nat.ble (Tri.atWord t fee) (FastBinary.masked a b t)) 651 &&
    Nat.beq (Nat.shiftRight fee (64*651)) 0

theorem feeCheck_sound {k i fee : ℕ} (hk : k ≤ 40) (hi : i < 19)
    (h : feeCheck k i fee = true) (t : ℕ) (ht : t ≤ 923) :
    lane t fee ≤ (nodeData k).binary i t := by
  simp only [feeCheck,Bool.and_eq_true] at h
  by_cases he : t < 651
  · have r := Nat.le_of_ble_eq_true (batch_spec h.1 he)
    rw [Tri.atWord_eq,FastBinary.masked_eq] at r
    exact r.trans (packed_charge hk hi ht)
  · have z : cut fee 651 = 0 := Nat.eq_of_beq_eq_true h.2
    have e := lane_cut fee (t-651) 651
    rw [z,show 651+(t-651)=t by omega] at e
    rw [← e]
    simp [lane]

theorem fee_match {R : Raw} {k j fee dst cap : ℕ}
    (hk : k ≤ 40) (hj : j < 18) (h : feeCheck k (j+1) fee = true)
    (base : ∀ b : Symbol, b ≠ overflow → R.base (j+1) b = lane b.val dst)
    (ceiling : ∀ b : Symbol, b ≠ overflow → R.cap (j+1) b = lane b.val cap) :
    Match R (nodeData k) j (effortColumn k (j+1)) fee dst cap := by
  refine ⟨?_,feeCheck_sound hk (by omega) h,base,ceiling⟩
  intro b hb
  have hv := regular hb
  change _ ≤ move18 k (j+1) b
  unfold effortColumn move18 distance
  rw [ite_eq_right (show b ≠ 721 from hb)]
  let w := min ((Grid.weightAt k (j+1)).1 / 10^102) (10^18)
  have hw : w * 360^2 / 160000000000 < 2^64 := by
    have : w ≤ 10^18 := min_le_right _ _
    omega
  rw [lane_vector (n:=721) _ hv]
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (min_le_left _ _))
  intro v h'
  apply lt_of_le_of_lt _ hw
  have : Fixed.gap v 360 ≤ 360 := by unfold Fixed.gap; omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left w (Nat.pow_le_pow_left this 2))

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
