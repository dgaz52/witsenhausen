module
public import Witsenhausen.SmallBenchmark
@[expose] public section

/-! Symmetric partial quadrature for the binary interaction.
Both signs use the same pair of absolute distances. The gap-dependent
scaling is applied once after summing, with one unit reserved for rounding. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary

def raw (a b : FixedMass) : ℕ := a.1*b.1/(a.2+b.2)

def pair (a b : ℕ → FixedMass) (j n : ℕ) : ℕ :=
  let u := 2*n + 1
  let v := gap j u
  let w := j+u
  raw (a v) (b w) + raw (a w) (b v)

def scale (j : ℕ) := j*j*(3932134400-j*j)
def den : ℕ := 512000*3932160000

def partialSum (a b : ℕ → FixedMass) (j n : ℕ) :=
  total (pair a b j) n * scale j / (den * 10^6) - 1

private theorem centerSplit (f : ℕ → ℕ) (n : ℕ) (hn : n ≤ 480) :
    total f (480+n) = total f (480-n) +
      total (fun r => f (479-r) + f (480+r)) n := by
  induction n with
  | zero => rw [Nat.sub_zero, Nat.add_zero, show ∀ (g : ℕ → ℕ), total g 0 = 0 from fun _ => rfl, Nat.add_zero]
  | succ n ih =>
    have he : total f (480-n) = total f (480-(n+1)) + f (479-n) := by
      rw [show 480-n = (479-n)+1 by omega, total, show 480-(n+1) = 479-n by omega]
    rw [← Nat.add_assoc, total, ih (by omega), he,
      show ∀ (g : ℕ → ℕ), total g (n+1) = total g n + g n from fun _ => rfl]
    omega

private theorem total_mono (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : total f n ≤ total f m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [total]; omega)

private theorem scaled (a b : FixedMass) (j : ℕ) :
    raw a b * scale j ≤ (quotient a b j + 1) * den := by
  rw [show quotient a b j = raw a b * scale j / den by
    simp only [quotient, raw, scale, den, mul_assoc]]
  have := Nat.mod_lt (raw a b * scale j) (by decide : 0 < den)
  have he := Nat.mod_add_div (raw a b * scale j) den
  rw [add_mul,one_mul,Nat.mul_comm _ den]
  omega

private def q (a b : ℕ → FixedMass) (j n : ℕ) :=
  quotient (a (gap (j+2*n) 959)) (b (gap (2*n) (959+j))) j

private theorem pair_le (a b : ℕ → FixedMass) (j n : ℕ) (hn : n < 480) :
    pair a b j n * scale j ≤ (q a b j (479-n) + q a b j (480+n) + 2) * den := by
  simp only [pair,q,gap]
  rw [show (j+2*(479-n)-959)+(959-(j+2*(479-n))) = j-(2*n+1)+(2*n+1-j) by omega,
    show (2*(479-n)-(959+j))+(959+j-2*(479-n)) = j+(2*n+1) by omega,
    show (j+2*(480+n)-959)+(959-(j+2*(480+n))) = j+(2*n+1) by omega,
    show (2*(480+n)-(959+j))+(959+j-2*(480+n)) = j-(2*n+1)+(2*n+1-j) by omega,
    add_mul]
  exact (Nat.add_le_add (scaled _ _ j) (scaled _ _ j)).trans (le_of_eq (by ring))

theorem partialSum_le (M : ℕ → ℕ → FixedMass) (i j n : ℕ) (hn : n ≤ 480) :
    partialSum (M (i-1)) (M i) j n ≤ binary18 M i j := by
  let a := M (i-1)
  let b := M i
  let f := q a b j
  have h : total (pair a b j) n * scale j ≤ (total f 960 + 10^6) * den := by
    rw [total_eq, Finset.sum_mul]
    refine (Finset.sum_le_sum (s := Finset.range n)
      (fun r hr => pair_le a b j r ((Finset.mem_range.mp hr).trans_le hn))).trans ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    apply Nat.mul_le_mul_right
    have hh := total_mono f (by omega : 480+n ≤ 960)
    rw [centerSplit f n hn, total_eq _ n] at hh
    change (∑ r ∈ Finset.range n, (f (479-r) + f (480+r))) + n*2 ≤ _
    omega
  change total (pair a b j) n * scale j / (den * 10^6) - 1 ≤ total f 960 / 10^6
  rw [← Nat.div_div_eq_div_mul]
  unfold den at *
  omega

def radius (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ 27 then 440 else if j ≤ 120 then 240
  else if j ≤ 340 then 40 else if j ≤ 400 then 110 else if j ≤ 650 then 280 else 0

def charge (M : ℕ → ℕ → FixedMass) (i j : ℕ) :=
  partialSum (M (i-1)) (M i) j (radius j)

theorem charge_le (M : ℕ → ℕ → FixedMass) (i j : ℕ) :
    charge M i j ≤ binary18 M i j :=
  partialSum_le _ _ _ _ (by unfold radius; split_ifs <;> decide)

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
