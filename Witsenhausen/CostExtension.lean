module

public import Witsenhausen.CostedEvaluation

@[expose] public section

/-!
# Costed evaluation of the effort table

The effort entry is stored as a nonnegative integer over a common dyadic
denominator. Expand the two grid midpoints, the square and the power of two
as operations on bounded unreduced words. Restoring division on their final
magnitudes computes the integer tag without using a rational floor primitive.
-/
namespace Witsenhausen.Numeric.EffortCost

open Bits Bits.Formula CellCost

/-- The restoring division register has the same padding as primitiveCost. -/
def width (w : ℕ) := 4*(w+1)

def floorTag (w : ℕ) (x : Word) : ℕ :=
  (divide (width w) x.num.natAbs x.den.natAbs).1

theorem floor_ratio (a b : ℕ) (hb : 0 < b) :
    ⌊(a:ℚ) / b⌋₊ = a / b := by
  have hp : (0:ℚ) < b := by exact_mod_cast hb
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · exact_mod_cast Nat.lt_mul_div_succ a hb |>.trans_eq (Nat.mul_comm _ _)

theorem floorTag_eq (w : ℕ) (x : Word) (hx : x.fits w) (h : 0 ≤ x.value) :
    floorTag w x = ⌊x.value⌋₊ := by
  have hp : 0 < x.den.natAbs := Int.natAbs_pos.mpr x.nz
  have ha := hx.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show w ≤ width w by unfold width; omega))
  have he : x.value = (x.num.natAbs:ℚ) / x.den.natAbs := by
    rw [← abs_of_nonneg h, Word.value, abs_div]
    simp
  rw [floorTag, divide_eq _ _ _ ha hp, he, floor_ratio _ _ hp]

theorem tag_eq (d : ℕ) (a : ℚ) (ha : 0 ≤ a) :
    ScoreBits.tag d (DyadicRounding.lower d a) = ⌊a * 2^d⌋₊ := by
  have h : 0 ≤ a * 2^d := by positivity
  have hm : (0:ℚ) ≤ (⌊a * 2^d⌋ : ℤ) / (2^d:ℚ) := by
    apply div_nonneg _ (by positivity)
    exact_mod_cast Int.floor_nonneg.mpr h
  unfold ScoreBits.tag DyadicRounding.lower
  rw [max_eq_right hm, div_mul_cancel₀ _ (by positivity)]
  have he : (⌊a * 2^d⌋₊ : ℤ) = ⌊a * 2^d⌋ := Int.natCast_floor_eq_floor h
  rw [← he, Int.cast_natCast, Nat.floor_natCast]

variable {n : ℕ}

def input (q : ℚ) (h : q.num.natAbs + q.den ≤ n) : Formula n :=
  .leaf ⟨q.num, q.den, by exact_mod_cast q.den_ne_zero⟩ (by
    have h₂ := Nat.lt_two_pow_self (n := n)
    constructor
    · change q.num.natAbs < 2^n
      omega
    · change Int.natAbs (q.den:ℤ) < 2^n
      rw [Int.natAbs_natCast]
      omega)

theorem input_value (q : ℚ) (h : q.num.natAbs + q.den ≤ n) :
    (input q h).eval.value = q := by
  simp [input, eval, Word.value, Rat.num_div_den]

theorem center_value (hn : 6 ≤ n) {R N : ℕ} (hr : R ≤ n) (hN : N ≤ n)
    (i : Fin N) : (center hn R N i.val).eval.value = mid R i := by
  simp only [center, eval, Op.run, Word.add_value, Word.sub_value, Word.div_value,
    Word.mul_value, lit_value hn 0 (by omega), lit_value hn 1 (by omega),
    lit_value hn 2 (by omega), lit_value hn R (by omega), lit_value hn N (by omega),
    lit_value hn i.val (by omega), mid]
  norm_num

def scaled (hn : 6 ≤ n) (K S : Formula n) (z : Params)
    (i : Fin z.cells) (j : Fin z.actions) : Formula n :=
  let t := center hn z.T z.actions j.val
  let u := center hn z.R z.cells i.val
  let delta := node .minus t (node .times S u)
  node .times (node .times K (power hn delta 2)) (power hn (lit hn 2) z.d)

theorem scaled_value (hn : 6 ≤ n) (K S : Formula n) (z : Params)
    (hT : z.T ≤ n) (hA : z.actions ≤ n) (hR : z.R ≤ n) (hC : z.cells ≤ n)
    (i : Fin z.cells) (j : Fin z.actions) :
    (scaled hn K S z i j).eval.value =
      K.eval.value * (mid z.T j - S.eval.value * mid z.R i)^2 * 2^z.d := by
  simp only [scaled, eval, Op.run, Word.mul_value, Word.sub_value, power_value,
    center_value hn hT hA j, center_value hn hR hC i, lit_value hn 2 (by omega)]
  norm_num

/-- Traverse the expression once and charge each rational operation on return. -/
def visit (w : ℕ) : Formula n → Word × ℕ
  | .leaf a _ => (a, 0)
  | .node op e f =>
    let x := visit w e
    let y := visit w f
    (op.run x.1 y.1, x.2 + y.2 + primitiveCost w)

theorem visit_eq (w : ℕ) (e : Formula n) : visit w e = (e.eval, e.charge w) := by
  induction e with
  | leaf => rfl
  | node op e f ih₁ ih₂ => simp only [visit, ih₁, ih₂, eval, charge]

/-- One padded division round per bit. The comparison and conditional
subtraction get the same five-scan allowance on either branch. -/
def restore (w : ℕ) : ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ
  | 0, _, _ => ((0,0),0)
  | m+1, a, b =>
    let z := restore w m (a/2) b
    let r := 2*z.1.2+a%2
    (if r < b then (2*z.1.1, r) else (2*z.1.1+1, r-b), z.2 + 5*scanCost w)

theorem restore_eq (w m a b : ℕ) :
    restore w m a b = (divide m a b, repeatCost (5*scanCost w) m) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [restore, ih, divide, repeatCost]

/-- The integer register and total charge for a nonnegative scaled entry. -/
def run (w : ℕ) (e : Formula n) : ℕ × ℕ :=
  let v := visit w e
  let u := restore (width w) (width w) v.1.num.natAbs v.1.den.natAbs
  (u.1.1, v.2 + u.2)

theorem run_eq (w : ℕ) (e : Formula n) :
    run w e = (floorTag w e.eval, e.charge w + divideCost (width w)) := by
  simp only [run, visit_eq, restore_eq, floorTag, divideCost]

theorem scaled_budget (hn : 6 ≤ n) (K S : Formula n) (hK : K.size = 1) (hS : S.size = 1)
    (z : Params) (hd : z.d ≤ n) (i : Fin z.cells) (j : Fin z.actions) :
    let e := scaled hn K S z i j
    e.eval.fits (operandBits n) ∧ (run (operandBits n) e).2 ≤ slotCost n := by
  intro e
  let f := node .plus e (lit hn 0)
  have hs : f.size ≤ formulaSlots n := by
    unfold f e scaled
    simp only [size, power_size, center, lit_size, hK, hS]
    unfold formulaSlots
    dsimp only
    linarith [Nat.zero_le (n^3), Nat.zero_le (n^2)]
  have hc := (slot_fits n f hs).2
  unfold f at hs hc
  rw [size, lit_size] at hs
  rw [charge] at hc
  refine ⟨(slot_fits n e (by omega)).1, ?_⟩
  have h : divideCost (width (operandBits n)) ≤ primitiveCost (operandBits n) := by
    unfold primitiveCost width
    dsimp only
    omega
  rw [run_eq]
  dsimp only
  omega

theorem bounds (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    let n := scale k σ p
    k.num.natAbs + k.den ≤ n ∧ σ.num.natAbs + σ.den ≤ n ∧ z.d ≤ n ∧
      z.T ≤ n ∧ z.actions ≤ n := by
  intro z n
  have he : n = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
  have hc : 1 + inputSize k σ + z.T + z.d ≤ coreSize k σ p := by
    unfold coreSize z
    dsimp only
    omega
  unfold inputSize at hc
  unfold Params.actions
  omega

def expression (k σ : ℚ) (p : ℕ) (i : Fin (params k σ p).cells)
    (j : Fin (params k σ p).actions) : Formula (scale k σ p) :=
  scaled (parameters_fit k σ p i).1 (input k (bounds k σ p).1)
    (input σ (bounds k σ p).2.1) (params k σ p) i j

def effort (k σ : ℚ) (p : ℕ) (i : Fin (params k σ p).cells)
    (j : Fin (params k σ p).actions) :=
  run (operandBits (scale k σ p)) (expression k σ p i j)

/-- Every first-stage effort entry of the actual solver can be produced
directly in integer-tag form within one slot of the padded arithmetic model.
The scale and table dimensions are supplied by the existing stage schedule. -/
theorem effort_entry_costed (k σ : ℚ) (hk : 0 ≤ k) (p : ℕ) :
    let z := params k σ p
    ∀ i : Fin z.cells, ∀ j : Fin z.actions,
      let r := effort k σ p i j
      let e := expression k σ p i j
      r.1 = ScoreBits.tag z.d ((adaptiveData z k σ).a i j) ∧
      (r.1:ℚ) / 2^z.d = (adaptiveData z k σ).a i j ∧
      e.eval.fits (operandBits (scale k σ p)) ∧ r.2 ≤ slotCost (scale k σ p) := by
  intro z i j r e
  obtain ⟨hn,hR,hC,_⟩ := parameters_fit k σ p i
  obtain ⟨hK,hS,hd,hT,hA⟩ := bounds k σ p
  have he : e.eval.value = k * (mid z.T j - σ * mid z.R i)^2 * 2^z.d := by
    unfold e expression
    rw [scaled_value _ _ _ _ hT hA hR hC, input_value, input_value]
  have hw : e.eval.fits (operandBits (scale k σ p)) ∧ r.2 ≤ slotCost (scale k σ p) :=
    scaled_budget hn (input k hK) (input σ hS) rfl rfl z hd i j
  have hr : r.1 = ScoreBits.tag z.d ((adaptiveData z k σ).a i j) := by
    change (run (operandBits (scale k σ p)) e).1 =
      ScoreBits.tag z.d (DyadicRounding.lower z.d (k * (mid z.T j - σ * mid z.R i)^2))
    rw [run_eq, tag_eq _ _ (by positivity)]
    dsimp only
    rw [floorTag_eq _ _ hw.1 (by rw [he]; positivity), he]
  refine ⟨hr, ?_, hw⟩
  rw [hr, ScoreBits.effort_tag, mul_div_cancel_right₀ _ (by positivity)]


/-- Charge each entry once without reuse between entries. -/
def tableCharge (k σ : ℚ) (p : ℕ) :=
  ∑ i : Fin (params k σ p).cells, ∑ j : Fin (params k σ p).actions, (effort k σ p i j).2

theorem tableCharge_scale (k σ : ℚ) (hk : 0 ≤ k) (p : ℕ) :
    let n := scale k σ p
    tableCharge k σ p ≤ 2^154 * n^29 := by
  intro n
  let z := params k σ p
  have hT : z.actions ≤ n := (bounds k σ p).2.2.2.2
  have hC : z.cells ≤ n :=
    (parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  calc
    tableCharge k σ p ≤ ∑ _i : Fin z.cells, ∑ _j : Fin z.actions, slotCost n :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (effort_entry_costed k σ hk p i j).2.2.2
    _ = z.cells * (z.actions * slotCost n) := by simp
    _ ≤ n * (n * (2^154*n^27)) := Nat.mul_le_mul hC
      (Nat.mul_le_mul hT (slotCost_bound n (scale_pos k σ p)))
    _ = 2^154 * n^29 := by ring

/-- A single exponential with linear exponent bounds one complete effort
table in the padded charge model. Schedule setup, the remaining tables and
prefix enumeration are excluded. -/
theorem tableCharge_linear_exponent (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, tableCharge k σ p ≤ 2^(K*(p+1)) := by
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨154+29*E, fun p => ?_⟩
  calc
    tableCharge k σ p ≤ 2^154 * (scale k σ p)^29 := tableCharge_scale k σ hk.le p
    _ ≤ 2^154 * (2^(E*(p+1)))^29 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _)
    _ = (2:ℕ)^(154+E*(p+1)*29) := by rw [pow_add, ← pow_mul]
    _ ≤ 2^((154+29*E)*(p+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Witsenhausen.Numeric.EffortCost

