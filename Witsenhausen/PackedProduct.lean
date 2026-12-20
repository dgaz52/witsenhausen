module
public import Witsenhausen.SourceBits
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
open Finset

def encode (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :=
  Packed.code B (fun k => f (n-k)) n

private theorem code_sum (B : ℤ) (f : ℕ → ℤ) (n k : ℕ) (hk : k ≤ n) :
    Packed.code B (fun j => f (n-j)) k = ∑ j ∈ range (k+1), f (n-k+j) * B^j := by
  induction k with
  | zero => simp [Packed.code]
  | succ k ih =>
    rw [Packed.code, ih (by omega), sum_range_succ' _ (k+1), Finset.sum_mul]
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show n-(k+1)+(j+1)=n-k+j by omega, pow_succ, mul_assoc]

theorem encode_eq (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    encode B f n = ∑ j ∈ range (n+1), f j * B^j := by
  simpa [encode] using code_sum B f n n le_rfl

private theorem triangle (h : ℕ → ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ l ∈ range (j+1), h l (j-l)) =
      ∑ l ∈ range (n+1), ∑ j ∈ range (n+1), if l+j ≤ n then h l j else 0 := by
  have h1 (j : ℕ) (hj : j ∈ range (n+1)) :
      (∑ l ∈ range (j+1), h l (j-l)) =
      ∑ l ∈ range (n+1), if l ≤ j then h l (j-l) else 0 := by
    rw [← sum_filter, show (range (n+1)).filter (fun l => l ≤ j) = range (j+1) by
      ext l
      simp only [mem_filter, mem_range] at *
      omega]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← sum_filter, ← sum_filter]
  refine Finset.sum_bij' (fun j _ => j-l) (fun j _ => l+j) ?_ ?_ ?_ ?_ ?_
  all_goals intro j hj; simp only [mem_filter,mem_range] at hj ⊢
  all_goals omega

theorem product_code (B : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    encode B f n * encode B g n ≡
      encode B (fun j => ∑ l ∈ range (j+1), f l * g (j-l)) n [ZMOD B^(n+1)] := by
  rw [encode_eq, encode_eq, encode_eq]
  let h (l j : ℕ) := f l * g j * B^(l+j)
  have he : (∑ j ∈ range (n+1), (∑ l ∈ range (j+1), f l*g (j-l))*B^j) =
      ∑ j ∈ range (n+1), ∑ l ∈ range (j+1), h l (j-l) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun l hl => ?_
    dsimp only [h]
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hl))]
  rw [he, triangle, Finset.sum_mul]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun l _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [show f l * B^l * (g j * B^j) = f l*g j * B^(l+j) by rw [pow_add]; ring]
  split
  · dsimp only [h]
    rw [sub_self]
    exact dvd_zero _
  · rw [sub_zero]
    exact dvd_mul_of_dvd_right (pow_dvd_pow B (by omega : n+1 ≤ l+j)) _

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
