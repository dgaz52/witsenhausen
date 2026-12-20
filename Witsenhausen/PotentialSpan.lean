module
public import Witsenhausen.PotentialFast
public import Witsenhausen.PotentialTest
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Mixed
open DP Batch

/-! Sparse verification of a fixed mixed row. Slots are numbered
201*q + t - 400. The same word may be checked in independent subranges
with distinct truncation radii. A zero slot bypasses the integral. -/

def col (s : ℕ) : Bin := ⟨(s / 201) % 8, by omega⟩
def width (s : ℕ) : ℕ := 400 + s % 201

def Span (k i : ℕ) (p : Bin) (w start len : ℕ) : Prop :=
  ∀ s, start ≤ s → s < start + len →
    lane s w < 2^61 ∧ lane s w ≤ (nodeData k).mixed i (width s) p (col s)

def checkOne (k i : ℕ) (p : Bin) (w s r : ℕ) : Bool :=
  let x := atLane s w
  if Nat.beq x 0 then true else
    Nat.ble x 2305843009213693951 &&
      Nat.ble x (smallCharge k i (width s) p (col s) r)

def check (k i : ℕ) (p : Bin) (w start len r : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun n prev => prev && checkOne k i p w (Nat.add start n) r) len

variable {k i j start len r w : ℕ} {p : Bin}

theorem checkOne_sound (hk : k ≤ 40) (hi : 2 ≤ i)
    {s : ℕ} (h : checkOne k i p w s r = true) :
    lane s w < 2^61 ∧ lane s w ≤ (nodeData k).mixed i (width s) p (col s) := by
  simp only [checkOne,atLane_eq] at h
  split at h
  · rename_i hzero
    rw [Nat.eq_of_beq_eq_true hzero]
    exact ⟨by decide,Nat.zero_le _⟩
  · rw [Bool.and_eq_true,smallCharge_eq] at h
    have hlow := Nat.le_of_ble_eq_true h.1
    exact ⟨by omega,(Nat.le_of_ble_eq_true h.2).trans (charge_le hk hi _ _ _ _)⟩

theorem checked (hk : k ≤ 40) (hi : 2 ≤ i) (h : check k i p w start len r = true) :
    Span k i p w start len := by
  induction len with
  | zero => intro s hs hl; omega
  | succ n ih =>
    change (check k i p w start n r && checkOne k i p w (start+n) r) = true at h
    rw [Bool.and_eq_true] at h
    intro s hs hl
    by_cases e : s = start+n
    · subst s; exact checkOne_sound hk hi h.2
    · exact ih h.1 s hs (by omega)

theorem Span.append {m : ℕ} (a : Span k i p w start len)
    (b : Span k i p w (start+len) m) : Span k i p w start (len+m) := by
  intro s hs hl
  by_cases e : s < start+len
  · exact a s hs e
  · exact b s (by omega) (by omega)

def blank (w start len : ℕ) : Bool :=
  Nat.beq (Nat.land (cut w start) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 len)) 1)) 0

theorem Span.zero (h : blank w start len = true) : Span k i p w start len := by
  have he : cut w start &&& (2^(64*len) - 1) = 0 := by
    have e : cut w start &&& ((1 <<< (64*len))-1) = 0 := Nat.eq_of_beq_eq_true h
    rwa [Nat.shiftLeft_eq,one_mul] at e
  rw [Nat.and_two_pow_sub_one_eq_mod] at he
  intro s hs hl
  have hx := congrArg (lane (s-start)) he
  rw [Raw.low_lane (by omega : s-start < len),lane_cut, Nat.add_sub_of_le hs,
    show lane (s-start) 0 = 0 by simp [lane]] at hx
  rw [hx]
  exact ⟨by decide,Nat.zero_le _⟩

def position (w : ℕ) := Nat.shiftLeft w 17216

theorem position_lane (w l : ℕ) : lane l (position w) =
    if l < 269 then 0 else lane (l-269) w := by
  change lane l (w <<< 17216) = _
  apply Nat.eq_of_testBit_eq
  intro b
  split
  · rw [testBit_lane,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases h : b < 64
    · simp [show ¬17216 ≤ 64*l+b by omega]
    · simp [h]
  · rw [testBit_lane,testBit_lane,Nat.testBit_shiftLeft]
    simp [show 17216 ≤ 64*l+b by omega,show 64*l+b-17216 = 64*(l-269)+b by omega]

theorem Span.ok {g : ℤ} (h : Span k (j+2) p w 0 804) (hj : j < 16)
    (hg : bucket g = some p) : Raw.mixedOk (nodeData k) j g (position w) := by
  intro l hl
  rw [position_lane]
  split
  · exact ⟨by decide,Nat.zero_le _⟩
  · rename_i hp
    have hw := h (l-269) (by omega) (by omega)
    have he : gap l = (width (l-269) : ℤ) := by
      rw [gap,ite_eq_right (by omega),ite_eq_right hp,width]
      omega
    have hq : tag l = some (col (l-269)) := by rw [tag,ite_eq_right hp]; rfl
    have ht : 400 ≤ width (l-269) ∧ width (l-269) ≤ 600 := by unfold width; omega
    unfold four
    rw [he,hq,ite_eq_left (by omega),hg,Int.toNat_natCast]
    exact hw

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Mixed
