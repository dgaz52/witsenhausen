module

public import Witsenhausen.BitBudget

@[expose] public section

/-!
# Charged evaluation of the Gaussian cell moments

The two alternating truncations in massBounds each use a difference of
Taylor antiderivatives at cell endpoints. The formulas below construct
those differences from bounded natural literals. Powers and factorials
are expanded. Neither the rational coefficients nor the endpoints are
treated as constant-cost inputs.
-/
namespace Witsenhausen.Numeric.CellCost
open Bits Bits.Formula

variable {n : ℕ}

def lit (hn : 6 ≤ n) (a : ℕ) : Formula n :=
  .leaf ⟨(a % 2^n : ℕ), 1, by decide⟩ (by
    constructor
    · exact Nat.mod_lt a (show 0 < (2:ℕ)^n by positivity)
    · simpa using (show 1 < (2:ℕ)^n from Nat.one_lt_two_pow (by omega)))

theorem capacity (hn : 6 ≤ n) : 4*n+4 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

theorem lit_value (hn : 6 ≤ n) (a : ℕ) (h : a ≤ 4*n+4) :
    (lit hn a).eval.value = (a : ℚ) := by
  simp [lit, eval, Word.value, Nat.mod_eq_of_lt (h.trans_lt (capacity hn))]

theorem lit_size (hn : 6 ≤ n) (a : ℕ) : (lit hn a).size = 1 := rfl

def power (hn : 6 ≤ n) (x : Formula n) : ℕ → Formula n
  | 0 => lit hn 1
  | j+1 => .node .times (power hn x j) x

def fact (hn : 6 ≤ n) : ℕ → Formula n
  | 0 => lit hn 1
  | j+1 => .node .times (lit hn (j+1)) (fact hn j)

theorem power_value (hn : 6 ≤ n) (x : Formula n) (j : ℕ) :
    (power hn x j).eval.value = x.eval.value ^ j := by
  induction j with
  | zero => rw [power, lit_value hn 1 (by omega)]; simp
  | succ j ih => simp only [power, eval, Op.run, Word.mul_value, ih, pow_succ]

theorem fact_value (hn : 6 ≤ n) (j : ℕ) (hj : j ≤ 2*n+1) :
    (fact hn j).eval.value = (j.factorial : ℚ) := by
  induction j with
  | zero => rw [fact, lit_value hn 1 (by omega)]; simp
  | succ j ih =>
    simp only [fact, eval, Op.run, Word.mul_value, lit_value hn (j+1) (by omega),
      ih (by omega), Nat.factorial_succ, Nat.cast_mul]

theorem power_size (hn : 6 ≤ n) (x : Formula n) (j : ℕ) :
    (power hn x j).size = 1+j*(x.size+1) := by
  induction j with
  | zero => simp [power, lit_size]
  | succ j ih => rw [power, size, ih]; ring

theorem fact_size (hn : 6 ≤ n) (j : ℕ) :
    (fact hn j).size = 1+2*j := by
  induction j with
  | zero => simp [fact, lit_size]
  | succ j ih => rw [fact, size, lit_size, ih]; omega

def term (hn : 6 ≤ n) (x : Formula n) (j : ℕ) : Formula n :=
  let c := node .quotient (node .minus (lit hn 0) (lit hn 1)) (lit hn 2)
  node .quotient (node .times (node .quotient (power hn c j) (fact hn j))
    (power hn x (2*j+1))) (lit hn (2*j+1))

theorem term_value (hn : 6 ≤ n) (x : Formula n) (j : ℕ) (hj : j ≤ 2*n+1) :
    (term hn x j).eval.value =
      (-1/2:ℚ)^j / j.factorial * x.eval.value^(2*j+1) / (↑(2*j+1 : ℕ) : ℚ) := by
  simp only [term, eval, Op.run, Word.div_value, Word.mul_value, power_value,
    Word.sub_value, fact_value hn j hj, lit_value hn (2*j+1) (by omega),
    lit_value hn 0 (by omega), lit_value hn 1 (by omega), lit_value hn 2 (by omega)]
  norm_num

def series (hn : 6 ≤ n) (x : Formula n) : ℕ → Formula n
  | 0 => lit hn 0
  | j+1 => node .plus (series hn x j) (term hn x j)

theorem series_value (hn : 6 ≤ n) (x : Formula n) (j : ℕ) (hj : j ≤ 2*n+2) :
    (series hn x j).eval.value =
      ∑ i ∈ Finset.range j, (-1/2:ℚ)^i / i.factorial * x.eval.value^(2*i+1) /
        (↑(2*i+1 : ℕ) : ℚ) := by
  induction j with
  | zero => rw [series, lit_value hn 0 (by omega)]; simp
  | succ j ih =>
    simp only [series, eval, Op.run, Word.add_value, ih (by omega),
      term_value hn x j (by omega), Finset.sum_range_succ]

theorem series_size (hn : 6 ≤ n) (x : Formula n) (hx : x.size ≤ 24)
    (j : ℕ) (hj : j ≤ 2*n+2) :
    (series hn x j).size ≤ 1+j*(120*n+100) := by
  induction j with
  | zero => simp [series, lit_size]
  | succ j ih =>
    have I := ih (by omega)
    have h := Nat.mul_le_mul_left (2*j+1) (show x.size+1 ≤ 25 by omega)
    simp only [series, term, size, power_size, fact_size, lit_size]
    rw [Nat.succ_mul j (120*n+100)]
    omega

def center (hn : 6 ≤ n) (R N i : ℕ) : Formula n :=
  let h := node .quotient (lit hn 1) (lit hn 2)
  let dx := node .quotient (node .times (lit hn 2) (lit hn R)) (lit hn N)
  node .plus (node .minus (lit hn 0) (lit hn R)) (node .times (node .plus (lit hn i) h) dx)

def left (hn : 6 ≤ n) (R N i : ℕ) : Formula n :=
  node .minus (center hn R N i) (node .quotient (lit hn R) (lit hn N))

def right (hn : 6 ≤ n) (R N i : ℕ) : Formula n :=
  node .plus (center hn R N i) (node .quotient (lit hn R) (lit hn N))

def moment (hn : 6 ≤ n) (R N i j : ℕ) : Formula n :=
  node .minus (series hn (right hn R N i) (j+1)) (series hn (left hn R N i) (j+1))

theorem moment_value (hn : 6 ≤ n) {R N : ℕ} (hr : R ≤ n) (hN : N ≤ n)
    (i : Fin N) (j : ℕ) (hj : j ≤ 2*n+1) :
    (moment hn R N i.val j).eval.value =
      primitiveE (mid R i + R/(N:ℚ)) j - primitiveE (mid R i - R/(N:ℚ)) j := by
  have hc : (center hn R N i.val).eval.value = mid R i := by
    simp only [center, eval, Op.run, Word.add_value, Word.sub_value, Word.div_value,
      Word.mul_value, lit_value hn 0 (by omega), lit_value hn 1 (by omega),
      lit_value hn 2 (by omega), lit_value hn R (by omega), lit_value hn N (by omega),
      lit_value hn i.val (by omega), mid]
    norm_num
  have ha : (left hn R N i.val).eval.value = mid R i - R/(N:ℚ) := by
    simp only [left, eval, Op.run, Word.sub_value, Word.div_value, hc,
      lit_value hn R (by omega), lit_value hn N (by omega)]
  have hb : (right hn R N i.val).eval.value = mid R i + R/(N:ℚ) := by
    simp only [right, eval, Op.run, Word.add_value, Word.div_value, hc,
      lit_value hn R (by omega), lit_value hn N (by omega)]
  simp only [moment, eval, Op.run, Word.sub_value, series_value hn _ (j+1) (by omega),
    primitiveE, ha, hb]

theorem moment_size (hn : 6 ≤ n) (R N i j : ℕ) (hj : j ≤ 2*n+1) :
    (moment hn R N i j).size ≤ 3+2*((2*n+2)*(120*n+100)) := by
  have ha := series_size hn (left hn R N i) (by
    simp only [left, center, size, lit_size]; decide) (j+1) (by omega)
  have hb := series_size hn (right hn R N i) (by
    simp only [right, center, size, lit_size]; decide) (j+1) (by omega)
  have hh := Nat.mul_le_mul_right (120*n+100) (show j+1 ≤ 2*n+2 by omega)
  rw [moment,size]
  omega

theorem pair_fits (hn : 6 ≤ n) (R N i q : ℕ) (hq : q ≤ n) :
    let u := moment hn R N i (2*q)
    let v := moment hn R N i (2*q+1)
    u.eval.fits (operandBits n) ∧ v.eval.fits (operandBits n) ∧
    u.charge (operandBits n) + v.charge (operandBits n) ≤ slotCost n := by
  intro u v
  let t := node .minus u v
  have ht : t.size ≤ formulaSlots n := by
    have hu := moment_size hn R N i (2*q) (by omega)
    have hv := moment_size hn R N i (2*q+1) (by omega)
    unfold t u v
    rw [size]
    unfold formulaSlots
    dsimp only
    linarith [Nat.zero_le (n^3)]
  have hc := (slot_fits n t ht).2
  unfold t at ht hc
  rw [size] at ht
  rw [charge] at hc
  exact ⟨(slot_fits n u (by omega)).1, (slot_fits n v (by omega)).1, by omega⟩

/-! ## Rational enclosures for π used by the Gaussian normalizer -/

def atanTerm (hn : 6 ≤ n) (x : Formula n) (j : ℕ) : Formula n :=
  let c := node .minus (lit hn 0) (lit hn 1)
  node .quotient (node .times (power hn c j) (power hn x (2*j+1))) (lit hn (2*j+1))

def atanSeries (hn : 6 ≤ n) (x : Formula n) : ℕ → Formula n
  | 0 => lit hn 0
  | j+1 => node .plus (atanSeries hn x j) (atanTerm hn x j)

theorem atanSeries_value (hn : 6 ≤ n) (x : Formula n) (j : ℕ) (hj : j ≤ 2*n+2) :
    (atanSeries hn x j).eval.value =
      ∑ i ∈ Finset.range j, (-1:ℚ)^i * x.eval.value^(2*i+1) / (↑(2*i+1 : ℕ) : ℚ) := by
  induction j with
  | zero => rw [atanSeries, lit_value hn 0 (by omega)]; simp
  | succ j ih =>
    simp only [atanSeries, eval, Op.run, Word.add_value, ih (by omega), Finset.sum_range_succ,
      atanTerm, Word.div_value, Word.mul_value, power_value, Word.sub_value,
      lit_value hn (2*j+1) (by omega), lit_value hn 0 (by omega), lit_value hn 1 (by omega)]
    norm_num

theorem atanSeries_size (hn : 6 ≤ n) (x : Formula n) (hx : x.size ≤ 24)
    (j : ℕ) (hj : j ≤ 2*n+2) :
    (atanSeries hn x j).size ≤ 1+j*(120*n+100) := by
  induction j with
  | zero => simp [atanSeries, lit_size]
  | succ j ih =>
    have I := ih (by omega)
    have h := Nat.mul_le_mul_left (2*j+1) (show x.size+1 ≤ 25 by omega)
    simp only [atanSeries, atanTerm, size, power_size, lit_size]
    rw [Nat.succ_mul j (120*n+100)]
    omega

def fifth (hn : 6 ≤ n) := node .quotient (lit hn 1) (lit hn 5)

def smallArg (hn : 6 ≤ n) :=
  node .quotient (lit hn 1) (node .minus (node .times (lit hn 16) (lit hn 15)) (lit hn 1))

def machin (hn : 6 ≤ n) (j k : ℕ) :=
  node .minus (node .times (lit hn 16) (atanSeries hn (fifth hn) (j+1)))
    (node .times (lit hn 4) (atanSeries hn (smallArg hn) (k+1)))

theorem machin_value (hn : 6 ≤ n) (j k : ℕ) (hj : j ≤ 2*n+1) (hk : k ≤ 2*n+1) :
    (machin hn j k).eval.value =
      16 * seriesA (5:ℚ)⁻¹ j - 4 * seriesA (239:ℚ)⁻¹ k := by
  have ha : (fifth hn).eval.value = (5:ℚ)⁻¹ := by
    simp only [fifth, eval, Op.run, Word.div_value, lit_value hn 1 (by omega),
      lit_value hn 5 (by omega)]
    norm_num
  have hb : (smallArg hn).eval.value = (239:ℚ)⁻¹ := by
    simp only [smallArg, eval, Op.run, Word.div_value, Word.sub_value, Word.mul_value,
      lit_value hn 1 (by omega), lit_value hn 16 (by omega), lit_value hn 15 (by omega)]
    norm_num
  simp only [machin, eval, Op.run, Word.mul_value, Word.sub_value, seriesA,
    atanSeries_value hn (fifth hn) (j+1) (by omega),
    atanSeries_value hn (smallArg hn) (k+1) (by omega), ha, hb,
    lit_value hn 16 (by omega), lit_value hn 4 (by omega)]
  norm_num

theorem machin_size (hn : 6 ≤ n) (j k : ℕ) (hj : j ≤ 2*n+1) (hk : k ≤ 2*n+1) :
    (machin hn j k).size ≤ 7+2*((2*n+2)*(120*n+100)) := by
  have ha := atanSeries_size hn (fifth hn) (by
    simp only [fifth, size, lit_size]; decide) (j+1) (by omega)
  have hb := atanSeries_size hn (smallArg hn) (by
    simp only [smallArg, size, lit_size]; decide) (k+1) (by omega)
  have h₁ := Nat.mul_le_mul_right (120*n+100) (show j+1 ≤ 2*n+2 by omega)
  have h₂ := Nat.mul_le_mul_right (120*n+100) (show k+1 ≤ 2*n+2 by omega)
  unfold machin
  simp only [size, lit_size]
  omega

/-- All four expanded rational series fit one slot together, before
square roots, clipping and the final divisions. -/
theorem joint_fits (hn : 6 ≤ n) (R N i q : ℕ) (hq : q ≤ n) :
    let u := moment hn R N i (2*q)
    let v := moment hn R N i (2*q+1)
    let y := machin hn (2*q+1) (2*q)
    let z := machin hn (2*q) (2*q+1)
    let L := operandBits n
    u.eval.fits L ∧ v.eval.fits L ∧ y.eval.fits L ∧ z.eval.fits L ∧
    u.charge L + v.charge L + y.charge L + z.charge L ≤ slotCost n := by
  intro u v y z L
  let t := node .plus (node .plus u v) (node .plus y z)
  have ht : t.size ≤ formulaSlots n := by
    have hu := moment_size hn R N i (2*q) (by omega)
    have hv := moment_size hn R N i (2*q+1) (by omega)
    have hy := machin_size hn (2*q+1) (2*q) (by omega) (by omega)
    have hz := machin_size hn (2*q) (2*q+1) (by omega) (by omega)
    unfold t
    simp only [size]
    unfold u v y z formulaSlots
    dsimp only
    linarith [Nat.zero_le (n^3)]
  have hc := (slot_fits n t ht).2
  unfold t at ht hc
  simp only [size] at ht
  simp only [charge] at hc
  unfold L
  exact ⟨(slot_fits n u (by omega)).1, (slot_fits n v (by omega)).1,
    (slot_fits n y (by omega)).1, (slot_fits n z (by omega)).1, by omega⟩

/-- Replace the four Taylor expressions in massBounds by the actual word
evaluations. The remaining postprocessing is kept separate from the charge. -/
def finish (q : ℕ) (u v y z : ℚ) : ℚ × ℚ :=
  let d₁ := max 1 (sqrtFloor (2*y) q)
  let d₂ := sqrtFloor (2*z) q + 1 / (2^q : ℚ)
  (max 0 (v / d₂), min 1 (u / d₁))

theorem finish_eq (hn : 6 ≤ n) {R N : ℕ} (hr : R ≤ n) (hN : N ≤ n)
    (i : Fin N) (q : ℕ) (hq : q ≤ n) :
    finish q (moment hn R N i.val (2*q)).eval.value
      (moment hn R N i.val (2*q+1)).eval.value
      (machin hn (2*q+1) (2*q)).eval.value (machin hn (2*q) (2*q+1)).eval.value =
    massBounds (mid R i - R/(N:ℚ)) (mid R i + R/(N:ℚ)) q := by
  rw [moment_value hn hr hN i _ (by omega), moment_value hn hr hN i _ (by omega),
    machin_value hn _ _ (by omega) (by omega), machin_value hn _ _ (by omega) (by omega)]
  rfl

/-- The mass algorithm uses these precise truncation indices in every table. -/
def orderAt (z : Params) (i : Fin z.cells) :=
  massDegree (mid z.R i - z.R/(z.cells:ℚ)) (mid z.R i + z.R/(z.cells:ℚ)) z.d

theorem parameters_fit (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ i : Fin z.cells,
      let n := scale k σ p
      6 ≤ n ∧ z.R ≤ n ∧ z.cells ≤ n ∧ orderAt z i ≤ n := by
  intro z i n
  have hl : orderAt z i ≤ degreeMax z := by
    unfold degreeMax
    exact le_trans (le_max_left _ _) (Finset.le_sup (f :=
      fun i : Fin z.cells => max (orderAt z i)
        (Finset.univ.sup fun j : Fin z.actions =>
          Finset.univ.sup fun r : RectIdx z.m z.l =>
            noiseDegree z.B z.H r (mid z.T j) (mid z.R i) z.d)) (Finset.mem_univ i))
  have hh : 6 ≤ orderAt z i := by unfold orderAt massDegree; omega
  have he : n = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
  have hR : z.R ≤ coreSize k σ p := by unfold coreSize z; dsimp only; omega
  unfold Params.cells
  omega

/-- A charged rational evaluator for every Gaussian cell in every actual solver
stage. Four expanded word formulas give the exact mass entry after finish and
rounding. The bound includes these formulas jointly and omits postprocessing,
degree selection and the other table entries. -/
theorem mass_entry_costed (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ i : Fin z.cells,
      let n := scale k σ p
      let hn := (parameters_fit k σ p i).1
      let q := orderAt z i
      let u := moment hn z.R z.cells i.val (2*q)
      let v := moment hn z.R z.cells i.val (2*q+1)
      let y := machin hn (2*q+1) (2*q)
      let t := machin hn (2*q) (2*q+1)
      let L := operandBits n
      DyadicRounding.lower z.d
        (finish q u.eval.value v.eval.value y.eval.value t.eval.value).1 =
          (adaptiveData z k σ).w i ∧
      u.eval.fits L ∧ v.eval.fits L ∧ y.eval.fits L ∧ t.eval.fits L ∧
      u.charge L + v.charge L + y.charge L + t.charge L ≤ slotCost n := by
  intro z i n hn q u v y t L
  obtain ⟨_, hr, hc, hq⟩ := parameters_fit k σ p i
  refine ⟨?_, joint_fits hn z.R z.cells i.val q hq⟩
  unfold u v y t
  rw [finish_eq hn hr hc i q hq]
  rfl

end Witsenhausen.Numeric.CellCost
