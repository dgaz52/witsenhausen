module
public import Witsenhausen.IndexedMoments
public import Mathlib.Data.Int.ModEq
@[expose] public section

/-! Signed leading coefficient extraction modulo the full 245-digit range.
The geometric quotient places a half-radix offset in each digit. -/

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open Packed

def R : ℤ := 2^36000

def headDigit (x : ℤ) : ℤ :=
  ((x + 2^35999 * (R^245 / (R-1))) >>> (244*36000 : ℕ)) % R - 2^35999

private theorem congruent_head {r x y : ℤ} (hr : 0 < r)
    (hx : x ≡ y [ZMOD r^245]) (c : ℤ) :
    (x+c) / r^244 % r = (y+c) / r^244 % r := by
  obtain ⟨z,hz⟩ := hx.symm.dvd
  have e : x+c = (y+c) + (z*r)*r^244 := by
    rw [show x = r^245*z + y from sub_eq_iff_eq_add.mp hz,pow_succ]
    ring
  rw [e,Int.add_mul_ediv_right _ _ (pow_ne_zero _ hr.ne'),Int.add_mul_emod_self_right]

theorem head_eq (f : ℕ → ℤ) (x : ℤ) (hx : x ≡ code R f 244 [ZMOD R^245])
    (h : ∀ j ≤ 244, |f j| < (2:ℤ)^35999) : headDigit x = f 0 := by
  have hp : 0 < R := by decide +kernel
  have hh : R = (2:ℤ)^35999 + 2^35999 := by decide +kernel
  have hr (i : ℕ) (hi : i ≤ 244) :
      0 ≤ f i + (2:ℤ)^35999 ∧ f i + 2^35999 < R := by
    have shift (a b r : ℤ) (e : r = b+b) (ha : |a| < b) : 0 ≤ a+b ∧ a+b < r := by
      have := abs_lt.mp ha
      omega
    exact shift _ _ _ hh (h i hi)
  have hs : (2:ℤ)^(244*36000) = R^244 := by
    rw [Nat.mul_comm,pow_mul,R]
  have hg : R^245 / (R-1) = code R (fun i => (1:ℤ)^i) 244 :=
    quotient R 1 244 (by simp) (by simp; decide +kernel)
  have cast_two (n : ℕ) : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by simp
  rw [headDigit,Int.shiftRight_eq_div_pow,cast_two,hs,congruent_head hp hx,hg,
    ← code_scale,← code_add]
  simp only [one_pow,mul_one]
  have hd := digit R hp _ 244 0 (by decide) hr
  rw [Nat.sub_zero] at hd
  rw [hd,add_sub_cancel_right]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
