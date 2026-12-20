module
public import Witsenhausen.SourceBits
@[expose] public section
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
open Packed

def base : ℤ := 2^50000
def half : ℤ := 2^49999
def correct (x : ℤ) := x + half * (base^401 / (base-1))
def lookup (x : ℤ) (j : ℕ) := (x >>> (50000*j)) % base - half

private theorem congruent {r x y : ℤ} (hr : 0 < r)
    (hx : x ≡ y [ZMOD r^401]) (c : ℤ) (j : ℕ) (hj : j ≤ 400) :
    (x+c) / r^j % r = (y+c) / r^j % r := by
  obtain ⟨z,hz⟩ := hx.symm.dvd
  have e : x+c = (y+c) + ((z*r^(400-j))*r)*r^j := by
    rw [show x = r^401*z + y from sub_eq_iff_eq_add.mp hz,
      show (401:ℕ) = (400-j)+1+j by omega,pow_add,pow_succ]
    ring
  rw [e,Int.add_mul_ediv_right _ _ (pow_ne_zero _ hr.ne'),Int.add_mul_emod_self_right]

theorem lookup_eq (f : ℕ → ℤ) (x : ℤ)
    (hx : x ≡ Packed.code base (fun i => f (400-i)) 400 [ZMOD base^401])
    (h : ∀ j ≤ 400, |f j| < half) (j : ℕ) (hj : j ≤ 400) :
    lookup (correct x) j = f j := by
  have hp : 0 < base := by decide +kernel
  have hh : base = half + half := by decide +kernel
  have hr (i : ℕ) (hi : i ≤ 400) :
      0 ≤ f (400-i) + half ∧ f (400-i) + half < base := by
    have := abs_lt.mp (h (400-i) (by omega))
    omega
  have hs : (2:ℤ)^(50000*j) = base^j := by rw [pow_mul,base]
  have hg : base^401 / (base-1) = Packed.code base (fun i => (1:ℤ)^i) 400 :=
    quotient base 1 400 (by simp) (by simp; decide +kernel)
  have cast_two (n : ℕ) : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by simp
  rw [lookup,correct,Int.shiftRight_eq_div_pow,cast_two,hs,congruent hp hx _ j hj,
    hg,← code_scale,← code_add]
  simp only [one_pow,mul_one]
  have hd := digit base hp _ 400 (400-j) (by omega) hr
  rw [show 400-(400-j) = j by omega] at hd
  rw [hd,add_sub_cancel_right]

def fastCode (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 400
  | n+1 => f (400-(n+1)) + (fastCode f n <<< (50000:ℕ))

theorem fastCode_eq (f : ℕ → ℤ) (n : ℕ) :
    fastCode f n = Packed.code base (fun i => f (400-i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fastCode,Int.shiftLeft_eq,ih,Packed.code]; rfl

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
