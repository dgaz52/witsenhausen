module
public import Witsenhausen.ShortMix
@[expose] public section

open MeasureTheory
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder

/-! Monomial recurrence for the exact polynomial Gaussian. The correction
of order 200 retains the full Taylor majorant. The same recurrence can be
used for the source and for the translated observation variable. -/

private lemma term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (-z)^(n+1) / ((n+1).factorial:ℝ))
      (-((-x)^n / (n.factorial:ℝ))) x := by
  have h : HasDerivAt (fun z : ℝ => -z) (-1) x := (hasDerivAt_id' x).neg
  convert (h.pow (n+1)).div_const ((n+1).factorial:ℝ) using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel]
  field_simp

private lemma sum_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (expSum (n+1)) (-(expSum n x)) x := by
  have h := HasDerivAt.fun_sum (u := Finset.range (n+1))
    (A := fun i z => (-z)^(i+1) / ((i+1).factorial:ℝ))
    (A' := fun i => -((-x)^i/(i.factorial:ℝ))) (fun i _ => term_deriv i x)
  rw [Finset.sum_neg_distrib] at h
  have he : expSum (n+1) = fun z => (∑ i ∈ Finset.range (n+1),
      (-z)^(i+1) / ((i+1).factorial:ℝ)) + 1 := by
    funext z
    unfold expSum
    rw [Finset.sum_range_succ']
    simp
  rw [he]
  exact h.add_const 1


noncomputable def kernel (d x : ℝ) := expSum 200 (x^2/(2*d))

noncomputable def moment (d u : ℝ) (k : ℕ) :=
  ∫ x in (0:ℝ)..u, kernel d x*x^k

theorem kernel_continuous (d : ℝ) : Continuous (kernel d) := by
  unfold kernel expSum
  exact continuous_finsetSum _ fun i _ => by fun_prop

private theorem step_derivative (d : ℝ) (hd : 0 < d) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => d*t^(k+1)*kernel d t)
      (d*(k+1)*(kernel d x*x^k) - kernel d x*x^(k+2) +
        (1/((2*d)^200*(200:ℕ).factorial))*x^(k+402)) x := by
  have he (z : ℝ) : expSum 199 z = expSum 200 z - z^200/(200:ℕ).factorial := by
    unfold expSum
    rw [Finset.sum_range_succ _ 200, Even.neg_pow (show Even 200 by decide)]
    exact (add_sub_cancel_right _ _).symm
  have h := (sum_deriv 199 (x^2/(2*d))).comp x (((hasDerivAt_id' x).pow 2).div_const (2*d))
  rw [he] at h
  convert (((hasDerivAt_id' x).pow (k+1)).const_mul d).mul h using 1 <;> try rfl
  unfold kernel
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply,Function.comp_apply]
  rw [div_pow,← pow_mul]
  field_simp
  ring

theorem step (d u : ℝ) (hd : 0 < d) (k : ℕ) :
    moment d u (k+2) =
    d*((k+1)*moment d u k - u^(k+1)*kernel d u) +
      (1/((2*d)^200*(200:ℕ).factorial))*(u^(k+403)/(k+403:ℝ)) := by
  have hc (l : ℕ) : Continuous (fun x => kernel d x*x^l) :=
    (kernel_continuous d).mul (continuous_id.pow l)
  have h₁ := ((hc k).const_mul (d*(k+1))).intervalIntegrable (μ := volume) 0 u
  have h₂ := (hc (k+2)).intervalIntegrable (μ := volume) 0 u
  have h₃ : IntervalIntegrable
      (fun x => 1/((2*d)^200*(200:ℕ).factorial)*x^(k+402)) volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => step_derivative d hd k x) ((h₁.sub h₂).add h₃)
  rw [intervalIntegral.integral_add (h₁.sub h₂) h₃,
    intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),zero_pow (by omega)] at h
  push_cast at h
  unfold moment
  linear_combination -h

def L := Nat.factorial 645

def divisor (k n : ℕ) := if k = 0 then 1 else 2*n+k

def weight (u k n : ℕ) := L / divisor k n * u^(2*n+k)

def piece (d u k b : ℕ) : ℕ → ℕ
  | 0 => if b = 0 then weight u k 0 else 0
  | n+1 => 2*d*(n+1)*piece d u k b n +
      if b = (n+1)%2 then weight u k (n+1) else 0

def init (d u k n : ℕ) := (piece d u k 0 n:ℤ) - piece d u k 1 n

def den (d n : ℕ) := L * (2*d)^n * n.factorial

theorem den_pos (d n : ℕ) (hd : 0 < d) : 0 < den d n := by
  unfold den L
  positivity

private theorem weight_eq (u k n : ℕ) (hk : k ≤ 2) (hn : n ≤ 200) :
    (weight u k n:ℝ) = (L:ℝ) * (u:ℝ)^(2*n+k) / divisor k n := by
  have hp : 0 < divisor k n := by unfold divisor; split <;> omega
  have hq : divisor k n ∣ L := Nat.dvd_factorial hp (by unfold divisor; split <;> omega)
  have hr : ((L / divisor k n:ℕ):ℝ) = (L:ℝ)/divisor k n := by
    rw [eq_div_iff (by positivity : (divisor k n:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel hq
  rw [weight,Nat.cast_mul,hr,Nat.cast_pow]
  ring

private theorem init_equation (d u k n : ℕ) :
    (init d u k (n+1):ℝ) = 2*d*(n+1)*(init d u k n:ℝ) +
      (-1:ℝ)^(n+1)*(weight u k (n+1):ℝ) := by
  unfold init
  rcases Nat.even_or_odd (n+1) with h|h
  · rw [h.neg_one_pow]
    simp only [piece,Nat.even_iff.mp h,ite_true,show ¬(1:ℕ)=0 by decide,ite_false]
    push_cast
    ring
  · rw [h.neg_one_pow]
    simp only [piece,Nat.odd_iff.mp h,ite_true,show ¬(0:ℕ)=1 by decide,ite_false]
    push_cast
    ring

private theorem init_sum (d u k n : ℕ) (hd : 0 < d) (hk : k ≤ 2) (hn : n ≤ 200) :
    (init d u k n:ℝ) / den d n = ∑ j ∈ Finset.range (n+1),
      (((-1:ℝ)/(2*d))^j / j.factorial) * ((u:ℝ)^(2*j+k) / divisor k j) := by
  have hl : 0 < (L:ℝ) := by unfold L; positivity
  induction n with
  | zero =>
    rw [Finset.sum_range_one,init,piece,piece,den]
    simp only [ite_true,ite_false,show ¬(1:ℕ)=0 by decide,
      Int.cast_natCast,Nat.cast_zero,sub_zero,weight_eq u k 0 hk hn]
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
    field_simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih (by omega),init_equation,add_div]
    congr 1
    · have h : (den d (n+1):ℝ) = 2*d*(n+1)*(den d n:ℝ) := by
        unfold den
        rw [Nat.factorial_succ,pow_succ]
        push_cast
        ring
      rw [h,mul_div_mul_left _ _ (by positivity)]
    · rw [weight_eq u k (n+1) hk hn,den,div_pow]
      push_cast
      field_simp

theorem init_kernel (d u : ℕ) (hd : 0 < d) :
    kernel d u = (init d u 0 200:ℝ) / den d 200 := by
  rw [init_sum _ _ _ _ hd (by decide) le_rfl,kernel,expSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [divisor,ite_true,Nat.cast_one,div_one,Nat.add_zero]
  rw [show -((u:ℝ)^2/(2*d)) = -1/(2*d)*(u:ℝ)^2 by ring,mul_pow,pow_mul]
  ring

theorem init_moment (d u k : ℕ) (hd : 0 < d) (hk : k ≤ 1) :
    moment d u k = (init d u (k+1) 200:ℝ) / den d 200 := by
  rw [init_sum _ _ _ _ hd (by omega) le_rfl,moment]
  have he (x : ℝ) : kernel d x * x^k =
      ∑ i ∈ Finset.range 201, ((-1/(2*d):ℝ)^i / i.factorial)*x^(2*i+k) := by
    unfold kernel expSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -(x^2/(2*d)) = -1/(2*d)*x^2 by ring,mul_pow,pow_add,pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero]
    unfold divisor
    rw [ite_eq_right (by omega : ¬ k+1=0)]
    push_cast
    ring
  · exact fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _

def extend (d u : ℕ) (h : ℤ) : ℕ → ℤ
  | 0 => init d u 1 200
  | 1 => init d u 2 200
  | k+2 => (d:ℤ)*((k+1)*extend d u h k - (u^(k+1):ℕ)*h) +
      ((L/(k+403) * u^(k+403):ℕ):ℤ)

def ladder (d u k : ℕ) : ℤ := extend d u (init d u 0 200) k

private theorem correction (d u k : ℕ) (hd : 0 < d) (hk : k ≤ 242) :
    (1/((2*(d:ℝ))^200*(200:ℕ).factorial))*((u:ℝ)^(k+403)/(k+403:ℝ)) =
      ((L/(k+403)*u^(k+403):ℕ):ℝ) / den d 200 := by
  have hp : k+403 ∣ L := Nat.dvd_factorial (by omega) (by omega)
  have hq : ((L/(k+403):ℕ):ℝ) = (L:ℝ)/((k+403:ℕ):ℝ) := by
    rw [eq_div_iff (by positivity : ((k+403:ℕ):ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel hp
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  rw [Nat.cast_mul,hq,den]
  push_cast
  field_simp

theorem ladder_eq (d u k : ℕ) (hd : 0 < d) (hk : k ≤ 244) :
    moment d u k = (ladder d u k:ℝ) / den d 200 := by
  unfold ladder
  induction k using Nat.twoStepInduction with
  | zero => exact init_moment d u 0 hd (by decide)
  | one => exact init_moment d u 1 hd le_rfl
  | more k ih _ =>
    rw [step _ _ (by positivity),ih (by omega),init_kernel _ _ hd,correction _ _ _ hd (by omega),
      extend]
    generalize (L/(k+403):ℕ) = z
    push_cast
    ring

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
