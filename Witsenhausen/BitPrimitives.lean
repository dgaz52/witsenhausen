module

public import Witsenhausen.Core

@[expose] public section


/-! # A padded bit-operation model

One iteration of a bit scan is charged eight bit operations for loads, a
full-adder or comparison cell, and a store. Signed arithmetic uses separate
signs and magnitudes. Counts describe this model, not a compiler trace.
-/
namespace Witsenhausen.Numeric
namespace Bits

/-- Schoolbook shift and add, reading the low multiplier bit first. -/
def school : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => 2*school n a (b/2) + if b%2=0 then 0 else a

theorem school_eq (n a b : ℕ) (hb : b < 2^n) : school n a b = a*b := by
  induction n generalizing b with
  | zero => simp only [pow_zero] at hb; simp [show b=0 by omega, school]
  | succ n ih =>
    rw [pow_succ] at hb
    rw [school, ih _ (by omega)]
    split
    · rw [show b = 2*(b/2) by omega] -- replace the rightmost factor
      simp [mul_left_comm]
    · have h : b = 2*(b/2)+1 := by omega
      conv_rhs => rw [h]
      ring

/-- Restoring division. The recursive call has processed the higher bits. -/
def divide : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0,0)
  | n+1, a, b =>
    let z := divide n (a/2) b
    let r := 2*z.2+a%2
    if r < b then (2*z.1, r) else (2*z.1+1, r-b)

theorem divide_eq (n a b : ℕ) (ha : a < 2^n) (hb : 0 < b) :
    divide n a b = (a/b, a%b) := by
  induction n generalizing a with
  | zero => simp only [pow_zero] at ha; simp [show a=0 by omega, divide]
  | succ n ih =>
    rw [pow_succ] at ha
    simp only [divide, ih (a/2) (by omega)]
    have h := Nat.div_add_mod (a/2) b
    have hm := Nat.mod_lt (a/2) hb
    have aux (q r : ℕ) (hr : r < b) (he : b*q+r = a) : (q,r) = (a/b,a%b) := by
      rw [← he, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp
    split
    · apply aux _ _ (by omega); rw [mul_left_comm]; omega
    · apply aux _ _ (by omega); rw [mul_add, mul_one, mul_left_comm]; omega

/-- Digit-by-digit square root, incorporating one pair of input bits. -/
def root : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a =>
    let r := 2*root n (a/4)
    if (r+1)*(r+1) ≤ a then r+1 else r

theorem root_eq (n a : ℕ) (ha : a < 4^n) : root n a = Nat.sqrt a := by
  induction n generalizing a with
  | zero => simp only [pow_zero] at ha; simp [show a=0 by omega, root]
  | succ n ih =>
    rw [pow_succ] at ha
    simp only [root, ih (a/4) (by omega)]
    let r := Nat.sqrt (a/4)
    have h₁ : 2*r ≤ Nat.sqrt a := by
      rw [Nat.le_sqrt, show 2*r*(2*r)=4*(r*r) by ring]
      have : r*r ≤ a/4 := Nat.sqrt_le _
      omega
    have h₂ : Nat.sqrt a < 2*r+2 := by
      rw [Nat.sqrt_lt, show (2*r+2)*(2*r+2)=4*((r+1)*(r+1)) by ring]
      have : a/4 < (r+1)*(r+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
      omega
    simp only [← Nat.le_sqrt]
    split <;> omega

/-- Two Euclidean steps suffice to reduce the second operand by a factor of two. -/
lemma halve (a b : ℕ) (hb : 0 < b) : 2*(b%(a%b)) < b ∨ a%b = 0 := by
  by_cases h : a%b=0
  · exact Or.inr h
  left
  have h₁ := Nat.mod_lt a hb
  have h₂ := Nat.mod_lt b (show 0 < a%b by omega)
  by_cases h₃ : 2*(a%b) ≤ b
  · omega
  rw [Nat.mod_eq_sub_mod h₁.le, Nat.mod_eq_of_lt (by omega)]
  omega

def euclid : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | n+1, a, b => if b = 0 then a else euclid n b (a%b)

theorem euclid_eq (n a b : ℕ) (hb : b < 2^n) :
    euclid (2*n) a b = Nat.gcd a b := by
  induction n generalizing a b with
  | zero => simp only [pow_zero] at hb; simp [show b=0 by omega, euclid]
  | succ n ih =>
    rw [pow_succ] at hb
    rw [mul_add, mul_one]
    by_cases h : b=0
    · simp [h, euclid]
    rw [euclid, ite_eq_right h, Nat.gcd_comm a b, Nat.gcd_rec]
    by_cases h' : a%b = 0
    · simp [h', euclid]
    rw [euclid, ite_eq_right h', Nat.gcd_rec (a%b)]
    have := (halve a b (by omega)).resolve_right h'
    rw [ih _ _ (by omega), Nat.gcd_comm]

end Bits
end Witsenhausen.Numeric


namespace Witsenhausen.Numeric
namespace Bits

/-- Fixed trip count, one charge for each iteration. -/
def repeatCost (charge : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => repeatCost charge n + charge

theorem repeatCost_eq (charge n : ℕ) : repeatCost charge n = n*charge := by
  induction n <;> simp [repeatCost, *, add_mul]

def scanCost (L : ℕ) := repeatCost 8 L
def schoolCost (L : ℕ) := repeatCost (4*scanCost L) L
def divideCost (L : ℕ) := repeatCost (5*scanCost L) L
def rootCost (L : ℕ) := repeatCost (schoolCost L + 4*scanCost L) L
def gcdCost (L : ℕ) := repeatCost (divideCost L + 2*scanCost L) (2*L)

end Bits
open Bits

/-- One padded charge covers four cross products, sign handling, comparison,
addition, a gcd, two exact divisions, and an integer square root. The
magnitude workspace is padded to four times the input size plus four. -/
def primitiveCost (w : ℕ) : ℕ :=
  let L := 4*(w+1)
  4*schoolCost L + 8*scanCost L + gcdCost L + 2*divideCost L + rootCost L

theorem primitiveCost_bound (w : ℕ) : primitiveCost w ≤ 2^16 * (w+1)^6 := by
  simp only [primitiveCost, schoolCost, scanCost, gcdCost, divideCost, rootCost, repeatCost_eq]
  ring_nf
  omega

end Witsenhausen.Numeric

namespace Witsenhausen.Numeric.Bits

/-- Unreduced rational words. Both components are signed so reciprocation
can swap components without a sign-normalization pass. -/
structure Word where
  num : ℤ
  den : ℤ
  nz : den ≠ 0

namespace Word

def value (x : Word) : ℚ := (x.num:ℚ)/x.den

def fits (x : Word) (w : ℕ) : Prop := x.num.natAbs < 2^w ∧ x.den.natAbs < 2^w

def add (x y : Word) : Word :=
  ⟨x.num*y.den+y.num*x.den,x.den*y.den,mul_ne_zero x.nz y.nz⟩

def neg (x : Word) : Word := ⟨-x.num,x.den,x.nz⟩

def sub (x y : Word) : Word := x.add y.neg

def mul (x y : Word) : Word := ⟨x.num*y.num,x.den*y.den,mul_ne_zero x.nz y.nz⟩

def inv (x : Word) : Word :=
  if h : x.num = 0 then x else ⟨x.den,x.num,h⟩

def div (x y : Word) : Word := x.mul y.inv

theorem add_value (x y : Word) : (x.add y).value = x.value + y.value := by
  have hx : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.nz
  have hy : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.nz
  unfold value add
  push_cast
  field_simp

theorem neg_value (x : Word) : x.neg.value = -x.value := by
  simp [value, neg, neg_div]

theorem sub_value (x y : Word) : (x.sub y).value = x.value - y.value := by
  rw [sub, add_value, neg_value, sub_eq_add_neg]

theorem mul_value (x y : Word) : (x.mul y).value = x.value * y.value := by
  simp [value, mul, div_mul_div_comm]

theorem inv_value (x : Word) : x.inv.value = x.value⁻¹ := by
  unfold inv
  split
  · rename_i h; simp [value, h]
  · simp [value, inv_div]

theorem div_value (x y : Word) : (x.div y).value = x.value / y.value := by
  rw [div, mul_value, inv_value, div_eq_mul_inv]

private lemma product_bound {a b : ℤ} {u v : ℕ}
    (ha : a.natAbs < 2^u) (hb : b.natAbs < 2^v) : (a*b).natAbs < 2^(u+v) := by
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt ha.le hb (by positivity)

theorem add_fits {x y : Word} {u v : ℕ} (hx : x.fits u) (hy : y.fits v) :
    (x.add y).fits (u+v+1) := by
  have h1 := product_bound hx.1 hy.2
  have h2 := product_bound hy.1 hx.2
  rw [Nat.add_comm v u] at h2
  have h3 := product_bound hx.2 hy.2
  have h4 := Int.natAbs_add_le (x.num*y.den) (y.num*x.den)
  simp only [fits, add, pow_succ]
  omega

theorem neg_fits {x : Word} {u : ℕ} (hx : x.fits u) : x.neg.fits u := by
  simpa only [fits, neg, Int.natAbs_neg] using hx

theorem sub_fits {x y : Word} {u v : ℕ} (hx : x.fits u) (hy : y.fits v) :
    (x.sub y).fits (u+v+1) := add_fits hx (neg_fits hy)

theorem mul_fits {x y : Word} {u v : ℕ} (hx : x.fits u) (hy : y.fits v) :
    (x.mul y).fits (u+v) := ⟨product_bound hx.1 hy.1, product_bound hx.2 hy.2⟩

theorem inv_fits {x : Word} {u : ℕ} (hx : x.fits u) : x.inv.fits u := by
  unfold inv
  split
  · exact hx
  · exact ⟨hx.2,hx.1⟩

theorem div_fits {x y : Word} {u v : ℕ} (hx : x.fits u) (hy : y.fits v) :
    (x.div y).fits (u+v) := mul_fits hx (inv_fits hy)

end Word
end Witsenhausen.Numeric.Bits

namespace Witsenhausen.Numeric.Bits

/-- Lexicographic comparison of binary digits from high to low. -/
def cmp : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, a, b =>
    if a/2 = b/2 then decide (a%2 ≤ b%2) else cmp n (a/2) (b/2)

theorem cmp_spec (n a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
    cmp n a b = true ↔ a ≤ b := by
  induction n generalizing a b with
  | zero => simp only [pow_zero] at ha hb; simp [cmp]; omega
  | succ n ih =>
    rw [pow_succ] at ha hb
    rw [cmp]
    split
    · rw [decide_eq_true_eq]; omega
    · rw [ih (a/2) (b/2) (by omega) (by omega)]; omega

/-- A signed comparison via cross subtraction, valid even with negative denominators. -/
def Word.le (x y : Word) : Bool :=
  let z := x.sub y
  if 0 < z.den then decide (z.num ≤ 0) else decide (0 ≤ z.num)

theorem Word.le_spec (x y : Word) : x.le y = true ↔ x.value ≤ y.value := by
  rw [← sub_nonpos, ← sub_value]
  let z := x.sub y
  unfold le
  dsimp only
  change (if 0 < z.den then decide (z.num ≤ 0) else decide (0 ≤ z.num)) = true ↔
    (z.num:ℚ)/z.den ≤ 0
  split
  · rename_i h
    rw [decide_eq_true_eq, div_le_iff₀ (by exact_mod_cast h : 0 < (z.den:ℚ)), zero_mul]
    exact_mod_cast Iff.rfl
  · rename_i h
    have hn : z.den < 0 := lt_of_le_of_ne (le_of_not_gt h) z.nz
    rw [decide_eq_true_eq, div_le_iff_of_neg (by exact_mod_cast hn : (z.den:ℚ) < 0), zero_mul]
    exact_mod_cast Iff.rfl

/-- Arithmetic trees count repeated occurrences separately, with no implicit
sharing. Arbitrary operation sequences with reused large values require a
separate operand-size invariant. -/
inductive Op where
  | plus | minus | times | quotient

def Op.run : Op → Word → Word → Word
  | .plus => Word.add
  | .minus => Word.sub
  | .times => Word.mul
  | .quotient => Word.div

theorem Op.fit (o : Op) {x y : Word} {u v : ℕ} (hx : x.fits u) (hy : y.fits v) :
    (o.run x y).fits (u+v+1) := by
  have aux (z : Word) (h : z.fits (u+v)) : z.fits (u+v+1) := by
    unfold Word.fits at *
    rw [pow_succ]
    omega
  cases o with
  | plus => exact Word.add_fits hx hy
  | minus => exact Word.sub_fits hx hy
  | times => exact aux _ (Word.mul_fits hx hy)
  | quotient => exact aux _ (Word.div_fits hx hy)

inductive Formula (w : ℕ) where
  | leaf (x : Word) (h : x.fits w)
  | node (o : Op) (s t : Formula w)

namespace Formula
variable {w : ℕ}

def size : Formula w → ℕ
  | .leaf _ _ => 1
  | .node _ s t => s.size + t.size + 1

def eval : Formula w → Word
  | .leaf x _ => x
  | .node o s t => o.run s.eval t.eval

theorem width (e : Formula w) : e.eval.fits (e.size*(w+1)) := by
  induction e with
  | leaf x h =>
    simp only [size, eval, one_mul, Word.fits, pow_succ]
    unfold Word.fits at h; omega
  | node o s t hs ht =>
    have he := o.fit hs ht
    have hl : s.size*(w+1)+t.size*(w+1)+1 ≤ (s.size+t.size+1)*(w+1) := by
      rw [add_mul, add_mul s.size, one_mul]; omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    exact ⟨lt_of_lt_of_le he.1 hp, lt_of_lt_of_le he.2 hp⟩

def charge (L : ℕ) : Formula w → ℕ
  | .leaf _ _ => 0
  | .node _ s t => charge L s + charge L t + primitiveCost L

theorem charge_bound (L : ℕ) (e : Formula w) :
    charge L e ≤ e.size * (2^16 * (L+1)^6) := by
  induction e with
  | leaf => simp [charge]
  | node o s t hs ht =>
    rw [charge, size, add_mul, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hs ht) (primitiveCost_bound _)

end Formula
end Witsenhausen.Numeric.Bits
