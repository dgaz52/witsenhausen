module
public import Witsenhausen.SourceBits
@[expose] public section

/-! Exact conversion from binomial rows to ordinary convolution. Scaling by
400! makes each lifted coefficient integral, including the boundary order
400. The common squared scale divides each contracted row exactly. -/

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution

def lift (E : ℕ → ℤ) (l : ℕ) := (Nat.factorial 400 / Nat.factorial l : ℕ) * E l

def conv (f g : ℕ → ℤ) (j : ℕ) :=
  ∑ l ∈ Finset.range (j+1), f l * g (j-l)

def src (E : ℕ → ℤ) (r l : ℕ) :=
  if l < 60 then lift (fun j => E (j+(2-r))) l else 0

theorem lift_mul (f g : ℕ → ℤ) (j l : ℕ) (hl : l ≤ j) (hj : j ≤ 400) :
    (j.factorial:ℤ) * (lift f l * lift g (j-l)) =
      (j.choose l:ℤ) * (f l * g (j-l)) * (Nat.factorial 400:ℤ)^2 := by
  have h : j.factorial * ((Nat.factorial 400 / l.factorial) *
        (Nat.factorial 400 / (j-l).factorial)) = j.choose l * (Nat.factorial 400)^2 := by
    calc
      _ = j.choose l * (l.factorial * (Nat.factorial 400 / l.factorial)) *
          ((j-l).factorial * (Nat.factorial 400 / (j-l).factorial)) := by
            rw [← Nat.choose_mul_factorial_mul_factorial hl]
            ring
      _ = _ := by
        rw [Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (hl.trans hj)),
          Nat.mul_div_cancel' (Nat.factorial_dvd_factorial ((Nat.sub_le j l).trans hj))]
        ring
  have he := congrArg (fun m : ℕ => (m:ℤ)) h
  simp only [Nat.cast_mul,Nat.cast_pow] at he
  unfold lift
  calc
    _ = ((j.factorial:ℤ) * (↑(Nat.factorial 400 / l.factorial) *
          ↑(Nat.factorial 400 / (j-l).factorial))) * (f l * g (j-l)) := by ring
    _ = _ := by rw [he]; ring

theorem scaled_conv (E g : ℕ → ℤ) (r j : ℕ) (hj : j ≤ 400) :
    (j.factorial:ℤ) * conv (src E r) (lift g) j =
      (∑ l ∈ Finset.range (min 60 (j+1)),
        (j.choose l:ℤ) * (E (l+(2-r)) * g (j-l))) * (Nat.factorial 400:ℤ)^2 := by
  rw [conv,Finset.mul_sum,Finset.sum_mul]
  have hs : Finset.range (min 60 (j+1)) ⊆ Finset.range (j+1) :=
    Finset.range_mono (min_le_right _ _)
  rw [← Finset.sum_subset hs (by
    intro l hl hn
    simp only [Finset.mem_range] at hl hn
    simp [src,show ¬ l < 60 by omega])]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [src,ite_eq_left (by omega)]
  exact lift_mul _ _ _ _ (by omega) hj

theorem row_scaled (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) (n : ℕ) (hn : n ≤ 200) :
    ((2*n).factorial:ℤ) * (conv (src E 0) (lift (D 0)) (2*n) -
      2*conv (src E 1) (lift (D 1)) (2*n) + conv (src E 2) (lift (D 2)) (2*n)) =
      IntegerMix.row E D n * (Nat.factorial 400:ℤ)^2 := by
  have hj : 2*n ≤ 400 := by omega
  rw [mul_add,mul_sub,mul_left_comm _ (2:ℤ),scaled_conv _ _ _ _ hj,scaled_conv _ _ _ _ hj,
    scaled_conv _ _ _ _ hj,IntegerMix.row,(IntegerMix.column_eq E D _ _).2]
  rw [← mul_assoc,← sub_mul,← add_mul]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  norm_num [IntegerMix.pair]
  ring

theorem row_eq (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) (n : ℕ) (hn : n ≤ 200) :
    IntegerMix.row E D n = ((2*n).factorial:ℤ) *
      (conv (src E 0) (lift (D 0)) (2*n) - 2*conv (src E 1) (lift (D 1)) (2*n) +
       conv (src E 2) (lift (D 2)) (2*n)) / (Nat.factorial 400:ℤ)^2 := by
  rw [row_scaled E D n hn,Int.mul_ediv_cancel _ (by positivity)]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
