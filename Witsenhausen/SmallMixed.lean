module
public import Witsenhausen.SmallBinary

@[expose] public section

/-! Downward-rounded mixed cells on the 18-decimal mass grid.
Factoring out one denominator before the four products avoids forming
the degree-five numerator in the executable expression. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

def mixTop (a b u v e : ℕ) :=
  2*a*b/e*(a+b) + u*b/e*(b+2*a) + v*a/e*(a+2*b) + u*v/e*(a+b)

def mix18Piece (a b c d u v : FixedMass) (j : ℕ) :=
  let z := c.2+d.2
  let e := z+u.2+v.2
  let top := mixTop a.1 b.1 u.1 v.1 e
  top/z*u.1/(z+u.2)*v.1/(z+v.2)*(j-1)^2/512000

private theorem strip (a b e : ℕ) : a/e*b*e ≤ a*b := by
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

private theorem top_bound (a b u v e : ℕ) :
    mixTop a b u v e * e ≤
      2*a*b*(a+b) + u*b*(b+2*a) + v*a*(a+2*b) + u*v*(a+b) := by
  unfold mixTop
  rw [add_mul,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (strip _ _ _) (strip _ _ _))
    (strip _ _ _)) (strip _ _ _)

private theorem chain (a b c x y : ℕ) : a/b*x/c*y*(b*c) ≤ a*x*y := by
  calc
    _ = (a/b*x/c*c)*b*y := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = a/b*b*x*y := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

private theorem reduce (t z r s u v e h : ℕ) :
    t/z*u/r*v/s*h/512000 * (z*r*s*e*512000) ≤ u*v*(t*e)*h := by
  calc
    _ = ((t/z*u/r*v/s*h/512000)*512000)*(z*r*s*e) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = ((t/z*u/r*v/s)*s)*(z*r)*e*h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.div_mul_le_self _ _)))
    _ ≤ t*u*v*e*h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (chain t z r u v))
    _ = _ := by ring

theorem piece_bound (a b c d u v : FixedMass) (j : ℕ) :
    mix18Piece a b c d u v j * (mixDen c.2 d.2 u.2 v.2 * 512000) ≤
      mixNum a.1 b.1 u.1 v.1 * (j-1)^2 := by
  let z := c.2+d.2
  let e := z+u.2+v.2
  exact (reduce (mixTop a.1 b.1 u.1 v.1 e) z (z+u.2) (z+v.2) u.1 v.1 e ((j-1)^2)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (top_bound _ _ _ _ _)))

private theorem num_scale (a b u v r : ℕ) :
    mixNum a b u v * r^5 = mixNum (a*r) (b*r) (u*r) (v*r) := by
  unfold mixNum
  dsimp only
  ring

private theorem den_scale (a b u v r : ℕ) :
    mixDen (a*r) (b*r) (u*r) (v*r) = mixDen a b u v * r^4 := by
  unfold mixDen
  dsimp only
  ring

private theorem combine (m z t r b w : ℕ) (hb : b*w = r) (h : m*(z*512000) ≤ t) :
    m*b*(z*r^4*w*512000) ≤ t*r^5 := by
  calc
    _ = m*(z*512000)*(b*w)*r^4 := by ring
    _ = m*(z*512000)*r^5 := by rw [hb]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem mix18Piece_le {A A' C C' U V a b c d u v : FixedMass}
    (ha : Encloses A a) (hb : Encloses A' b) (hc : Encloses C c) (hd : Encloses C' d)
    (hu : Encloses U u) (hv : Encloses V v) (hp : 0 < C.2) (j : ℕ) :
    mix18Piece a b c d u v j * B ≤ mixPiece A A' C C' U V j := by
  have hh : mixDen C.2 C'.2 U.2 V.2 ≤ mixDen (c.2*D) (d.2*D) (u.2*D) (v.2*D) := by
    have := hc.2
    have := hd.2
    have := hu.2
    have := hv.2
    dsimp only [mixDen]
    gcongr
  have hl : mixNum (a.1*D) (b.1*D) (u.1*D) (v.1*D) ≤ mixNum A.1 A'.1 U.1 V.1 := by
    have := ha.1
    have := hb.1
    have := hu.1
    have := hv.1
    dsimp only [mixNum]
    gcongr
  rw [den_scale] at hh
  rw [← num_scale] at hl
  rw [mixPiece,Nat.le_div_iff_mul_le (by dsimp only [mixDen]; positivity)]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
    _ ≤ _ := combine _ _ _ D B (10^215) (by decide) (piece_bound a b c d u v j)
    _ = _ := mul_right_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hl

def mix18Item (M : ℕ → ℕ → FixedMass) (i j : ℕ) (p q : DP.Bin) (n : ℕ) : ℕ :=
  let l := j+2*n-239
  let r := j+239-2*n
  mix18Piece (M (i-1) (l+2)) (M i (r+2)) (M (i-1) (l-2)) (M i (r-2))
    (M (i-2) (l+2*(binEnd p).toNat+4)) (M (i+1) (r+2*(binEnd q).toNat+4)) j

def mix18 (M : ℕ → ℕ → FixedMass) (i j : ℕ) (p q : DP.Bin) :=
  total (mix18Item M i j p q) 240 / 10^6

theorem mix18_le (k i j : ℕ) (p q : DP.Bin) (hi : 1 ≤ i) (hj : 320 ≤ j) :
    mix18 (mass18 k) i j p q ≤ mixedQ (node k) i j p q := by
  rw [show mixedQ (node k) i j p q = mixEntry k i j p q from (mixEntry_eq k i j p q hi hj).symm,
    mixEntry,mixUsing,mix18]
  apply round_total
  intro n _
  dsimp only [mix18Item,mixItem]
  exact mix18Piece_le (mass18_valid _ _ _) (mass18_valid _ _ _) (mass18_valid _ _ _)
    (mass18_valid _ _ _) (mass18_valid _ _ _) (mass18_valid _ _ _) (mass_pos _ _ _) _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
