module
public import Witsenhausen.IntegerEntry
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed

theorem gap_sq (a b : ℕ) : ((gap a b : ℕ):ℚ)^2 = ((a:ℚ)-b)^2 := by
  rw [gap]
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h]

theorem normal_gap (a b : ℕ) :
    normal (gap a b / 160) = normal (((a:ℚ)-b)/160) := by
  simp only [normal,div_pow,gap_sq]

theorem piece_eq (a b c d j : ℕ) (hj : j ≤ 923) :
    piece (a,b) (c,d) j =
    digits 40 (1/80 * (ratio ⟨a/10^255,b/10^255⟩ ⟨0,0⟩ ⟨c/10^255,d/10^255⟩ *
      ((j:ℚ)/80)^2) * (1-(1+((j:ℚ)/80)^2/4)*(1/80)^2/24)) := by
  unfold piece
  rw [← Nat.floor_div_eq_div (K := ℚ)]
  dsimp only [digits,ratio,times,plus]
  congr 1
  have he : j*j ≤ 3932134400 := le_trans (Nat.mul_le_mul hj hj) (by decide)
  rw [Nat.cast_mul, Nat.cast_sub he]
  push_cast
  rw [add_zero,← add_div]
  by_cases h : (b:ℚ)+d = 0
  · rw [h]
    simp
  field_simp
  ring

theorem finish (f : ℕ → ℕ) (n : ℕ) :
    total f n / 10^28 = digits 12 (∑ i ∈ Finset.range n, (f i : ℚ)/10^40) := by
  rw [total_eq, ← Nat.floor_div_eq_div (K := ℚ), digits, ← Finset.sum_div]
  push_cast
  congr 1
  ring

end Witsenhausen.ChainCertificate.Rational.Fixed
