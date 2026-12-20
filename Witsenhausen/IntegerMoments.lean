module
public import Witsenhausen.ReflectedArithmetic
@[expose] public section

open MeasureTheory
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Effort

/-! The source moments have integer recurrences with one denominator
per moment. The recurrence integrates the polynomial Gaussian majorant
exactly, without rounding or calls to a numerical library. -/

def S : ℕ := 10000000
def D : ℕ := 50*S^2
def L : ℕ := Nat.factorial 409

def term (u k b n : ℕ) : ℕ :=
  if n % 2 = b then
    let p := 2*n+k+1
    (L/p)*u^p
  else 0

def part (u k b : ℕ) : ℕ → ℕ
  | 0 => term u k b 0
  | n+1 => D*(n+1)*part u k b n + term u k b (n+1)

def num (u k n : ℕ) : ℤ := (part u k 0 n : ℤ) - part u k 1 n
def den (k n : ℕ) : ℕ := L * D^n * n.factorial * S^(k+1)


theorem den_pos (k n : ℕ) : 0 < den k n := by
  unfold den L D S
  positivity

private theorem term_eq (u k n : ℕ) (hk : k ≤ 8) (hn : n ≤ 200) :
    ((term u k 0 n:ℝ) - (term u k 1 n:ℝ)) =
      (-1:ℝ)^n * (L:ℝ) * (u:ℝ)^(2*n+k+1) / ((2:ℝ)*n+k+1) := by
  let p := 2*n+k+1
  have hp : 0 < p := by unfold p; omega
  have hd : p ∣ L := Nat.dvd_factorial hp (by unfold p; omega)
  have hq : ((L/p:ℕ):ℝ) = (L:ℝ)/(p:ℝ) := by
    rw [eq_div_iff (by positivity : (p:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel hd
  unfold p at hq
  push_cast at hq
  rcases Nat.even_or_odd n with h|h
  · rw [h.neg_one_pow]
    have he := Nat.even_iff.mp h
    simp only [term,he,ite_true,show ¬(0:ℕ)=1 by decide,ite_false,
      Nat.cast_mul,hq,Nat.cast_pow,Nat.cast_zero]
    ring
  · rw [h.neg_one_pow]
    have he := Nat.odd_iff.mp h
    simp only [term,he,ite_true,show ¬(1:ℕ)=0 by decide,ite_false,
      Nat.cast_mul,hq,Nat.cast_pow,Nat.cast_zero]
    ring

private noncomputable def single (u k n : ℕ) :=
  ((-1/50:ℝ)^n / n.factorial) *
    (((u:ℝ)/S)^(2*n+k+1) / ((2:ℝ)*n+k+1))

private theorem term_div (u k n : ℕ) (hk : k ≤ 8) (hn : n ≤ 200) :
    ((term u k 0 n:ℝ) - (term u k 1 n:ℝ)) / den k n = single u k n := by
  rw [term_eq u k n hk hn]
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  have hS : 0 < (S:ℝ) := by unfold S; positivity
  unfold single den D
  push_cast
  rw [div_pow, div_pow, mul_pow,← pow_mul, pow_add, pow_add]
  field_simp
  ring

private theorem den_succ (k n : ℕ) :
    (den k (n+1):ℝ) = (D:ℝ)*(n+1)*(den k n:ℝ) := by
  unfold den
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  ring

private theorem num_div (u k n : ℕ) (hk : k ≤ 8) (hn : n ≤ 200) :
    (num u k n:ℝ) / den k n = ∑ i ∈ Finset.range (n+1), single u k i := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, ← term_div _ _ _ hk hn,num,part,part]
    push_cast
    rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih (by omega),← term_div _ _ _ hk hn]
    have he : (num u k (n+1):ℝ) = (D:ℝ)*(n+1)*(num u k n:ℝ) +
        ((term u k 0 (n+1):ℝ) - (term u k 1 (n+1):ℝ)) := by
      unfold num
      simp only [part]
      push_cast
      ring
    have hd : 0 < (D:ℝ) := by unfold D S; positivity
    rw [he,add_div,den_succ]
    congr 1
    rw [mul_div_mul_left _ _ (by positivity)]

theorem moment (u k n : ℕ) (hk : k ≤ 8) (hn : n ≤ 200) :
    (∫ x in (0:ℝ)..((u:ℝ)/S), expSum n (x^2/50)*x^k) = (num u k n:ℝ) / den k n := by
  rw [num_div _ _ _ hk hn]
  have he (x : ℝ) : expSum n (x^2/50) * x^k =
      ∑ i ∈ Finset.range (n+1), ((-1/50:ℝ)^i / i.factorial)*x^(2*i+k) := by
    unfold expSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -(x^2/50) = -1/50*x^2 by ring,mul_pow,pow_add,pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero]
    unfold single
    push_cast
    rfl
  · exact fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem moment_between (u v k : ℕ) (hk : k ≤ 8) :
    (∫ x in ((u:ℝ)/S)..((v:ℝ)/S), expSum 200 (x^2/50)*x^k) =
      ((num v k 200:ℝ)-num u k 200) / den k 200 := by
  have hc : Continuous (fun x : ℝ => expSum 200 (x^2/50)*x^k) := by
    unfold expSum
    exact (continuous_finsetSum _ fun i _ => by fun_prop).mul (continuous_id.pow k)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ((u:ℝ)/S) (μ := volume)) (hc.intervalIntegrable _ ((v:ℝ)/S))
  rw [moment u k 200 hk le_rfl,moment v k 200 hk le_rfl] at h
  rw [sub_div]
  exact eq_sub_of_add_eq' h

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Effort
