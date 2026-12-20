module
public import Witsenhausen.PackedFront
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
open DP Batch

structure Shelf (k j : ℕ) where
  read : ℤ → ℕ
  sound : ∀ g, Raw.tripleOk (nodeData k) j g (read g)

theorem emptyTriple (k j : ℕ) (g : ℤ) : Raw.tripleOk (nodeData k) j g 0 := by
  intro i _
  rw [show lane i 0 = 0 by simp [lane]]
  exact ⟨by decide,Nat.zero_le _⟩

def Shelf.empty {k j : ℕ} : Shelf k j := ⟨fun _ => 0,emptyTriple k j⟩

def Shelf.single {k j g v : ℕ} (h : Triples.Valid k (j+2) g v) : Shelf k j where
  read i := if i = g then Triples.inflate v else 0
  sound i := by
    split
    · subst i; exact Triples.inflate_ok h
    · exact emptyTriple _ _ _

def Shelf.join {k j : ℕ} (n : ℕ) (L H : Shelf k j) : Shelf k j where
  read g := if g.toNat < n then L.read g else H.read g
  sound g := by split; exact L.sound g; exact H.sound g

def endRow (S D : Frame) (effort a : ℕ) :=
  Nat.ble (lane 721 D.base + lane 721 D.cap) (lane a S.base + lane 720 effort)

noncomputable def overflowTest (S D : Frame) (effort : ℕ) :=
  far 721 (lane 721 S.base) effort 0 0 D.base D.cap 0 && batch (endRow S D effort) 722

theorem overflow_sound {R : ℕ → Frame} {j effort : ℕ} {T : Tables}
    (h : overflowTest (R j) (R (j+1)) effort = true)
    (he : ∀ b : Symbol, lane (min 720 b.val) effort ≤ T.effort (j+1) b)
    {a b : Symbol} (ho : a = overflow ∨ b = overflow) :
    Step (raw R) T j a b := by
  rw [overflowTest,Bool.and_eq_true] at h
  have hb : lane b.val (R (j+1)).base + lane b.val (R (j+1)).cap ≤
      lane a.val (R j).base + lane (min 720 b.val) effort := by
    by_cases e : b = overflow
    · subst b
      exact Nat.le_of_ble_eq_true (batch_spec h.2 a.isLt)
    have hv := regular e
    have ha := ho.resolve_right e
    subst a
    have z := (far_sound h.1 hv).2 (by simp [lane])
    simpa only [show overflow.val = 721 by rfl,show lane b.val 0 = 0 by simp [lane],Nat.add_zero,
      min_eq_right (by omega : b.val ≤ 720)] using z
  have hc : (raw R).base (j+1) b + (raw R).cap (j+1) b ≤
      incoming T (raw R).labels j a b none := by
    rw [incoming,DP.common,ite_eq_left ho,add_zero]
    exact hb.trans (Nat.add_le_add (Nat.le_add_right _ _) (he b))
  exact ⟨(Nat.le_add_right _ _).trans hc,fun hn => False.elim (not_lt_of_ge hc hn)⟩

theorem effort_pay (k i : ℕ) (b : Symbol) :
    lane (min 720 b.val) (effortColumn k i) ≤ (nodeData k).effort i b := by
  change _ ≤ move18 k i b
  have e : distance b = Fixed.gap (min 720 b.val) 360 := by
    unfold distance Fixed.gap
    split
    · subst b; decide
    · rename_i h
      have := regular (b:=b) h
      omega
  unfold effortColumn move18
  rw [e]
  let w := min ((Grid.weightAt k i).1 / 10^102) (10^18)
  have hw : w * 360^2 / 160000000000 < 2^64 := by
    have : w ≤ 10^18 := min_le_right _ _
    omega
  rw [lane_vector (n:=721) _ (by omega : min 720 b.val < 721)]
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (min_le_left _ _))
  intro v h'
  apply lt_of_le_of_lt _ hw
  have : Fixed.gap v 360 ≤ 360 := by unfold Fixed.gap; omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left w (Nat.pow_le_pow_left this 2))

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
