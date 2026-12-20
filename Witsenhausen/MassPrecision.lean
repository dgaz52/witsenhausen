module

public import Witsenhausen.GaussianWidth
public import Witsenhausen.VerifiedEntries

@[expose] public section


namespace Witsenhausen.Numeric

def massDegree (a b : ℚ) (d : ℕ) : ℕ :=
  max ⌈3*a^2⌉₊ (max ⌈3*b^2⌉₊ (d+6))

def massEntry (R : ℕ) {n : ℕ} (i : Fin n) (d : ℕ) : ℚ :=
  let a := mid R i - R/(n:ℚ)
  let b := mid R i + R/(n:ℚ)
  DyadicRounding.lower d (massBounds a b (massDegree a b d)).1

theorem massEntry_spec (R : ℕ) {n : ℕ} (i : Fin n) (d : ℕ) :
    let a := mid R i - R/(n:ℚ)
    let b := mid R i + R/(n:ℚ)
    Accurate (stdGauss.real (Set.Ioc (a:ℝ) (b:ℝ))) (massEntry R i d) d := by
  intro a b
  have hab : a ≤ b := by
    have : 0 ≤ R/(n:ℚ) := by positivity
    unfold a b
    linarith
  let q := massDegree a b d
  have ha : ⌈3*a^2⌉₊ ≤ q := le_max_left _ _
  have hb : ⌈3*b^2⌉₊ ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq : d + 6 ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have h := massBounds_spec a b hab q
  have hw := massBounds_precise a b q d hab (Nat.ceil_le.mp (by omega)) (Nat.ceil_le.mp (by omega)) hq
  exact DyadicRounding.lower_spec (by positivity) h.1 h.2 (by simpa [a,b,q] using (Rat.cast_lt (K := ℝ)).mpr hw)
end Witsenhausen.Numeric

