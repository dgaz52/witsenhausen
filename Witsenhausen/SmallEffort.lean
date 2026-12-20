module
public import Witsenhausen.SmallTriple
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

def move18 (k i : ℕ) :=
  let w := (Grid.weightAt k i).1 / 10^102
  fun a => w * distance a ^ 2 / 160000000000

theorem move18_le (k i : ℕ) (a : DP.Symbol) : move18 k i a ≤ effortQ (node k) i a := by
  rw [← effort_eq,effort,move18,Grid.weightAt_eq]
  let w := (sourceFactor k i).1
  let z := distance a ^ 2
  have h := Nat.div_mul_le_self (w/10^102*z) 160000000000
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  calc
    _ = (w/10^102*z/160000000000*160000000000)*10^102 := by unfold w z; ring
    _ ≤ (w/10^102*z)*10^102 := Nat.mul_le_mul_right _ h
    _ = (w/10^102*10^102)*z := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

def smallRows (k : ℕ) :=
  let g := Grid.lattice
  memo 19 fun i =>
    let w := Grid.weightAt k i
    memo 1883 fun v => coarse w (g v)

theorem smallRows_eq (k : ℕ) : smallRows k = mass18 k := by
  simp only [smallRows,Grid.lattice,memo_eq]
  rfl

def left18 (M : ℕ → ℕ → FixedMass) (i g t : ℕ) :=
  if g ≤ 140 ∧ t ≤ 720 then triple18 M (i-2) (i-1) i g t else 0

def right18 (M : ℕ → ℕ → FixedMass) (i g t : ℕ) :=
  if g ≤ 140 ∧ t ≤ 720 then triple18 M i (i-1) (i-2) g t else 0

theorem left18_le (k i g t : ℕ) :
    left18 (mass18 k) i g t ≤ leftQ squareQ crossQ (node k) i g t := by
  unfold left18
  split
  · rename_i h
    exact (triple18_le k (i-2) (i-1) i g t h.1 h.2).trans_eq
      (rawEntry_eq k _ _ _ g t h.1 h.2)
  · exact Nat.zero_le _

theorem right18_le (k i g t : ℕ) :
    right18 (mass18 k) i g t ≤ rightQ squareQ crossQ (node k) i g t := by
  unfold right18
  split
  · rename_i h
    exact (triple18_le k i (i-1) (i-2) g t h.1 h.2).trans_eq
      (rawEntry_eq k _ _ _ g t h.1 h.2)
  · exact Nat.zero_le _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
