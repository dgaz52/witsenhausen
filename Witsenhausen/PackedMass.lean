module
public import Witsenhausen.PackedScale
public import Witsenhausen.FastBinaryPacked
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch

def lowWeight (w : FixedMass) := w.1 / 10^102 * 398942280401432 / 10^15
def topWeight (w : FixedMass) := upper (upper w.2 (10^102)*398942280401433) (10^15)

def goodW (c : ℕ) (w : FixedMass) : Prop :=
  c * 10^18 ≤ lowWeight w * 2^64 ∧ 0 < topWeight w ∧
  topWeight w * 2^64 ≤ (c+20000)*10^18

def goodG (x : ℕ) (g : FixedMass) : Prop :=
  x ≤ 10^18 ∧ x ≤ g.1 / 10^102 ∧ 0 < upper g.2 (10^102) ∧ upper g.2 (10^102) ≤ x+10

theorem high_bounds {x c : ℕ} {g w : FixedMass}
    (hx : goodG x g) (hc : goodW c w) (h : c < 2^64) :
    high x c ≤ (coarse w g).1 ∧ 0 < (coarse w g).2 ∧ (coarse w g).2 ≤ high x c + 2048 := by
  change x*c/2^64 ≤ lowWeight w*(g.1/10^102)/10^18 ∧
    0 < upper (topWeight w*upper g.2 (10^102)) (10^18) ∧
    upper (topWeight w*upper g.2 (10^102)) (10^18) ≤ x*c/2^64 + 2048
  rcases hx with ⟨xmax,hl,hp,hu⟩
  rcases hc with ⟨hw,wp,wh⟩
  constructor
  · have p := Nat.mul_le_mul hw hl
    rw [mul_right_comm c, Nat.mul_comm c x, mul_right_comm (lowWeight w)] at p
    omega
  have pos := Nat.mul_pos wp hp
  have p := Nat.mul_le_mul wh hu
  rw [mul_right_comm (topWeight w), mul_right_comm (c+20000)] at p
  rw [show (c+20000)*(x+10) = x*c + 10*c + 20000*x + 200000 by ring] at p
  unfold upper
  unfold upper at p pos
  omega

def checkSlice (test : ℕ → FixedMass → Bool) (x start : ℕ) : Grid.Samples → Bool
  | [] => true
  | a::l => test (lane start x) a && checkSlice test x (start+1) l

theorem slice_sound {test : ℕ → FixedMass → Bool} {f : ℕ → FixedMass}
    {x start : ℕ} {l : Grid.Samples} (hg : Grid.check f start l = true)
    (hc : checkSlice test x start l = true) (j : ℕ) (hj : start ≤ j) (he : j < start+l.length) :
    test (lane j x) (f j) = true := by
  induction l generalizing start with
  | nil => simp at he; omega
  | cons a l ih =>
    simp only [Grid.check,Bool.and_eq_true,beq_iff_eq] at hg
    simp only [checkSlice,Bool.and_eq_true] at hc
    simp only [List.length_cons] at he
    by_cases h : start = j
    · subst j
      rw [← show a = f start from Prod.ext hg.1.1 hg.1.2]
      exact hc.1
    exact ih hg.2 hc.2 (by omega) (by omega)

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
