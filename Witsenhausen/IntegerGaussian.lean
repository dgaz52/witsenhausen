module
public import Mathlib.Algebra.Order.Floor.Semifield
public import Witsenhausen.RationalBinary
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed

/- Adapted for rational inputs from Google DeepMind, PaperLib/Algebra/Order/FloorDiv.lean,
Nat.ceil_div_natCast, revision 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Licensed under Apache-2.0. -/
theorem ceilQuot (a n : ℕ) : ⌈(a : ℚ) / n⌉₊ = (a + n - 1) / n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    refine eq_of_forall_ge_iff fun c ↦ ?_
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hp), Nat.div_le_iff_le_mul_add_pred hp,
      Nat.add_sub_assoc hp, Nat.add_le_add_iff_right, mul_comm, ← Nat.cast_mul, Nat.cast_le]

def scale : ℕ := 10^120
def unpack (p : ℕ × ℕ) : Box := ⟨p.1 / (scale:ℚ),p.2 / (scale:ℚ)⟩
def upper (a b : ℕ) := (a+b-1)/b
def sq (p : ℕ × ℕ) := (p.1*p.1/scale, upper (p.2*p.2) scale)

theorem unpack_sq (p : ℕ × ℕ) :
    unpack (sq p) = trim (times (unpack p) (unpack p)) := by
  have h (n : ℕ) : (n:ℚ)/scale*(n/scale)*10^120 = ↑(n*n)/(scale:ℚ) := by
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp only [unpack, sq, trim, times, h, Nat.floor_div_eq_div, ceilQuot, upper]
  simp only [scale,Nat.cast_pow,Nat.cast_ofNat]

def seed (a b : ℕ) := ((b-a)*scale/b, upper (b*scale) (b+a))
def run (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => seed a b
  | n+1 => sq (run a (2*b) n)

theorem unpack_seed (a b : ℕ) (hb : 0 < b) :
    unpack (seed a b) = trim ⟨max 0 (1-(a:ℚ)/b),1/(1+(a:ℚ)/b)⟩ := by
  have hp : (0:ℚ) < b := by positivity
  have l : max 0 (1-(a:ℚ)/b)*10^120 = ↑((b-a)*scale)/(b:ℚ) := by
    rw [Nat.cast_mul]
    by_cases h : a ≤ b
    · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast h))),
        Nat.cast_sub h]
      simp only [scale,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hp).mpr (by exact_mod_cast le_of_not_ge h))),
        Nat.sub_eq_zero_of_le (le_of_not_ge h)]
      simp
  have u : 1/(1+(a:ℚ)/b)*10^120 = ↑(b*scale)/(↑(b+a):ℚ) := by
    simp only [scale,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  simp only [unpack, seed, trim, l, u, Nat.floor_div_eq_div, ceilQuot, upper]
  simp only [scale,Nat.cast_pow,Nat.cast_ofNat]

theorem unpack_run (a b n : ℕ) (hb : 0 < b) :
    unpack (run a b n) = enclose ((a:ℚ)/b) n := by
  induction n generalizing b with
  | zero => exact unpack_seed a b hb
  | succ n ih =>
    rw [run, unpack_sq, ih _ (by positivity), enclose, show (a:ℚ)/b/2 = a/↑(2*b) by push_cast; ring]

end Witsenhausen.ChainCertificate.Rational.Fixed
