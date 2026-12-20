module
public import Witsenhausen.GridEvaluator
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

def D : ℕ := 10^237
def B : ℕ := 10^22

def Encloses (X x : FixedMass) := x.1 * D ≤ X.1 ∧ X.2 ≤ x.2 * D

theorem round_up (a b : ℕ) (hb : 0 < b) : a ≤ upper a b * b := by
  unfold upper
  have h := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm b] at h
  have := Nat.mod_lt (a+b-1) hb
  omega

def coarse (w g : FixedMass) : FixedMass :=
  let wl := w.1 / 10^102 * 398942280401432 / 10^15
  let wr := upper (upper w.2 (10^102) * 398942280401433) (10^15)
  (wl * (g.1 / 10^102) / 10^18, upper (wr * upper g.2 (10^102)) (10^18))

theorem lo_scale (w a g : ℕ) :
    w / 10^102 * a / 10^15 * (g / 10^102) / 10^18 * D ≤ w*a*g := by
  have h := Nat.div_mul_le_self (w / 10^102 * a / 10^15 * (g / 10^102)) (10^18)
  have hw := Nat.div_mul_le_self (w / 10^102 * a) (10^15)
  calc
    _ = (w / 10^102 * a / 10^15 * (g / 10^102) / 10^18 * 10^18) * (10^102 * 10^15 * 10^102) := by unfold D; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = (w / 10^102 * a / 10^15 * 10^15 * 10^102) * (g / 10^102 * 10^102) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) (Nat.div_mul_le_self _ _)
    _ = (w / 10^102 * 10^102) * a * g := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

theorem hi_scale (w a g : ℕ) :
    w*a*g ≤ upper (upper (upper w (10^102)*a) (10^15) * upper g (10^102)) (10^18) * D := by
  have hw := round_up w (10^102) (by decide)
  have hg := round_up g (10^102) (by decide)
  have h := round_up (upper w (10^102)*a) (10^15) (by decide)
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right a hw) hg
    _ = (upper w (10^102)*a) * upper g (10^102) * (10^102 * 10^102) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = (upper (upper w (10^102)*a) (10^15) * upper g (10^102)) * (10^102 * 10^15 * 10^102) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (round_up _ (10^18) (by decide))
    _ = _ := by unfold D; ring

theorem coarse_valid (w g : FixedMass) : Encloses (product w g) (coarse w g) :=
  ⟨lo_scale _ _ _,hi_scale _ _ _⟩

def mass18 (k i v : ℕ) := coarse (Grid.weightAt k i) (Grid.gaussianTable v)

theorem mass18_valid (k i v : ℕ) : Encloses (mass k i v) (mass18 k i v) := by
  rw [mass18,Grid.weightAt_eq,Grid.gaussianTable_eq]
  exact coarse_valid _ _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
