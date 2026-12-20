module
public import Witsenhausen.FastBinaryRecover
@[expose] public section

/-! Carry-free summation of the eight integer moments. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
open Batch

def join : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 2^80*join n (fun r => f (r+1))

theorem join_add (n : ℕ) (f g : ℕ → ℕ) :
    join n (fun r => f r + g r) = join n f + join n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [join,join,join,ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

def fieldAt (v r : ℕ) := v / (2^80)^r % 2^80

theorem fieldAt_join {n : ℕ} {f : ℕ → ℕ} (h : ∀ r, f r < 2^80)
    (r : ℕ) (hr : r < n) : fieldAt (join n f) r = f r := by
  induction n generalizing f r with
  | zero => omega
  | succ n ih =>
    rw [join,fieldAt]
    cases r with
    | zero =>
      simp only [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (h _)
    | succ r =>
      rw [pow_succ' ((2:ℕ)^80) r,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (h _),zero_add]
      exact ih (f := fun i => f (i+1)) (fun i => h _) r (by omega)

theorem polynomial_congr (a b n : ℕ) {f g : ℕ → ℕ} (h : ∀ r < n, f r = g r) :
    polynomial a b n f = polynomial a b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [polynomial,polynomial,h 0 (by omega),ih (f := fun r => f (r+1))
      (g := fun r => g (r+1)) (fun r hr => h _ (by omega))]

theorem recover_join (k i j n : ℕ) {f : ℕ → ℕ} (h : ∀ r, f r < 2^80) :
    recover k i j n (fieldAt (join n f)) = recover k i j n f := by
  unfold recover forecast project
  rw [polynomial_congr _ _ n (fieldAt_join h)]

private theorem moment_le (y z h u r : ℕ) (hy : y ≤ z) (hh : h ≤ u*z) :
    moment y z h r ≤ u := by
  induction r generalizing h with
  | zero =>
    rw [moment]
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hh)
  | succ r ih =>
    rw [moment]
    exact ih _ (Nat.mul_le_mul (Nat.div_le_of_le_mul (by rw [mul_comm]; exact hh)) hy)

private theorem features_le (i v y r : ℕ) : features (reference i v) y r ≤ 2^64 := by
  apply moment_le _ _ _ _ _ (by omega)
  have h := lane_lt v (massWord 0 i)
  exact Nat.mul_le_mul (by unfold reference; omega) (by omega)

theorem aggregate_lt (i j n r : ℕ) (hn : n ≤ 480) : aggregate i j n r < 2^80 := by
  have hu : aggregate i j n r ≤ n * (2^64 + 2^64) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change aggregate i j n r + duo i j n r ≤ _
      rw [add_mul,one_mul]
      exact Nat.add_le_add (ih (by omega))
        (Nat.add_le_add (features_le _ _ _ _) (features_le _ _ _ _))
  omega

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
