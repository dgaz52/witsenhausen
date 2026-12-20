module

public import Witsenhausen.CostAdvance

@[expose] public section

/-!
# Costed polynomial inputs to the noise decoder

The coefficient weights use digit square roots. Rectangle coordinates are
read as bounded binary integers. The evaluator expands both midpoint
formulas and all powers, including the dyadic denominators.
-/
namespace Witsenhausen.Numeric.NoiseCost

open Bits Bits.Formula CellCost EffortCost
variable {n m l : ℕ}

def coord (hn : 6 ≤ n) (r : RectIdx m l) (j : ℕ) : Formula n :=
  if h : j < m+1 then
    node .minus (node .quotient
      (node .plus (node .times (lit hn 2) (lit hn (r ⟨j,h⟩).val)) (lit hn 1))
      (power hn (lit hn 2) l)) (lit hn 1)
  else lit hn 0

theorem coord_value (hn : 6 ≤ n) (r : RectIdx m l) (hl : l ≤ n) (j : ℕ) :
    (coord hn r j).eval.value = repCodeRat m l r j := by
  unfold coord repCodeRat
  split
  · rename_i h
    have hb := (r ⟨j,h⟩).isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
    have hc : (lit hn (r ⟨j,h⟩).val).eval.value = ((r ⟨j,h⟩).val:ℚ) := by
      simp [lit, eval, Word.value, Nat.mod_eq_of_lt hb]
    simp only [eval, Op.run, Word.sub_value, Word.div_value, Word.add_value,
      Word.mul_value, hc, power_value, lit_value hn 1 (by omega),
      lit_value hn 2 (by omega), repCoordRat]
    norm_num
    ring
  · rw [lit_value hn 0 (by omega), Nat.cast_zero]

theorem coord_size (hn : 6 ≤ n) (r : RectIdx m l) (hl : l ≤ n) (j : ℕ) :
    (coord hn r j).size ≤ 2*n+10 := by
  unfold coord
  split <;> simp only [size, lit_size, power_size] <;> omega

def work (n : ℕ) := 4*(operandBits n+1)

/-- Each term computes one integer square root during construction.
The second component records this additional cost. -/
def weight (hn : 6 ≤ n) (j : ℕ) : Formula n × ℕ :=
  let b := MassCost.digits (work n) (work n) (j-1)
  (power hn (node .quotient (lit hn 4) (lit hn (b.1+1))) j, b.2)

theorem root_le (n : ℕ) : rootCost (work n) ≤ primitiveCost (operandBits n) := by
  unfold primitiveCost work
  dsimp only
  exact Nat.le_add_left _ _

theorem weight_value (hn : 6 ≤ n) (j : ℕ) (hj : j ≤ n) :
    (weight hn j).1.eval.value = weightRat j := by
  have hw : n ≤ work n := by
    have h : 1 ≤ formulaSlots n := by unfold formulaSlots; dsimp only; omega
    have h' := Nat.mul_le_mul_right (n+1) h
    unfold work operandBits
    omega
  have hr : j-1 < 4^work n := by
    exact lt_of_lt_of_le ((show j-1 ≤ n by omega).trans_lt (Nat.lt_two_pow_self (n:=n)))
      ((Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  have hs := Nat.sqrt_le_self (j-1)
  simp only [weight, MassCost.digits_eq, root_eq _ _ hr, power_value, eval, Op.run,
    Word.div_value, lit_value hn 4 (by omega), lit_value hn (Nat.sqrt (j-1)+1) (by omega)]
  unfold weightRat
  split
  · subst j; simp
  · norm_num

def summand (hn : 6 ≤ n) (r : RectIdx m l) (x : Formula n) (s j : ℕ) :
    Formula n × ℕ :=
  let k := j+s
  let w := weight hn k
  let c := node .times (lit hn (if s = 0 then 1 else k)) w.1
  (node .times (node .times c (coord hn r k)) (power hn x j), w.2)

def accumulate (hn : 6 ≤ n) (f : ℕ → Formula n × ℕ) : ℕ → Formula n × ℕ
  | 0 => (lit hn 0,0)
  | j+1 =>
    let a := accumulate hn f j
    let b := f j
    (node .plus a.1 b.1, a.2 + b.2)

theorem accumulate_value (hn : 6 ≤ n) (f : ℕ → Formula n × ℕ) (d : ℕ) :
    (accumulate hn f d).1.eval.value = ∑ j ∈ Finset.range d, (f j).1.eval.value := by
  induction d with
  | zero => simp [accumulate,lit_value hn 0 (by omega)]
  | succ d ih => simp only [accumulate,eval,Op.run,Word.add_value,ih,Finset.sum_range_succ]

def polys (hn : 6 ≤ n) (r : RectIdx m l) (x : Formula n) (s : ℕ) :=
  accumulate hn (summand hn r x s) (m+1-s)

theorem polys_value (hn : 6 ≤ n) (r : RectIdx m l) (x : Formula n)
    (hm : m ≤ n) (hl : l ≤ n) :
    (polys hn r x 0).1.eval.value = poly r x.eval.value ∧
    (polys hn r x 1).1.eval.value = derivPoly r x.eval.value := by
  simp only [polys, accumulate_value, Nat.sub_zero, Nat.add_sub_cancel, poly, derivPoly]
  constructor
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [summand, Nat.add_zero, ↓reduceIte, eval, Op.run, Word.mul_value,
      lit_value hn 1 (by omega), Nat.cast_one, one_mul, weight_value hn j (by omega),
      coord_value hn r hl, power_value]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [summand, Nat.one_ne_zero, ↓reduceIte, eval, Op.run, Word.mul_value,
      lit_value hn (j+1) (by omega), weight_value hn (j+1) (by omega),
      coord_value hn r hl, power_value]

theorem accumulate_bound (hn : 6 ≤ n) (r : RectIdx m l) (x : Formula n)
    (hx : x.size ≤ 40) (hl : l ≤ n) (s d : ℕ) (hs : s ≤ 1) (hd : d ≤ n+1) :
    let a := accumulate hn (summand hn r x s) d
    a.1.size ≤ 1+d*(48*n+32) ∧ a.2 ≤ d*primitiveCost (operandBits n) := by
  induction d with
  | zero => simp [accumulate, lit_size]
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hc := coord_size hn r hl (d+s)
    have h := Nat.mul_le_mul_left d (show x.size+1 ≤ 41 by omega)
    intro a
    constructor
    · unfold a
      simp only [accumulate, summand, weight, size, power_size, lit_size]
      rw [Nat.succ_mul d (48*n+32)]
      omega
    · unfold a
      simp only [accumulate, summand, weight, MassCost.digits_eq]
      rw [Nat.succ_mul d (primitiveCost (operandBits n))]
      exact Nat.add_le_add h₂ (root_le n)

def compute (a : Formula n × ℕ) : Word × ℕ :=
  let b := visit (operandBits n) a.1
  (b.1, b.2 + a.2)

theorem polys_bound (hn : 6 ≤ n) (r : RectIdx m l) (x : Formula n)
    (hx : x.size ≤ 40) (hm : m ≤ n) (hl : l ≤ n) (s : ℕ) (hs : s ≤ 1) :
    let b := compute (polys hn r x s)
    b.1.fits (operandBits n) ∧ b.2 ≤ 2*slotCost n := by
  let a := polys hn r x s
  have hd : m+1-s ≤ n+1 := by omega
  obtain ⟨h₁,h₂⟩ := accumulate_bound hn r x hx hl s (m+1-s) hs hd
  have h : 1+(n+1)*(48*n+32) ≤ formulaSlots n := by
    unfold formulaSlots
    dsimp only
    linarith only [Nat.zero_le n, Nat.zero_le (n^3), Nat.zero_le (n^2)]
  have ha := slot_fits n a.1 (h₁.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_right (48*n+32) hd) 1).trans h))
  have h' : n+1 ≤ formulaSlots n := by
    linarith only [h,Nat.zero_le n, Nat.zero_le (n^2)]
  have hb : a.2 ≤ slotCost n := h₂.trans (Nat.mul_le_mul_right _ (hd.trans h'))
  simp only [compute, visit_eq, two_mul]
  exact ⟨ha.1, Nat.add_le_add ha.2 hb⟩

def inputY (hn : 6 ≤ n) (z : Params) (j : Fin z.actions) (i : Fin z.cells) : Formula n :=
  node .plus (center hn z.T z.actions j.val) (center hn z.R z.cells i.val)

def inputs (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) :=
  let hn := (parameters_fit k σ p i).1
  let y := inputY hn (params k σ p) j i
  (compute (polys hn r y 0), compute (polys hn r y 1))

theorem rect_bounds (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    z.m ≤ scale k σ p ∧ z.l ≤ scale k σ p := by
  intro z
  have he : scale k σ p = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
  have h : z.m + z.l ≤ coreSize k σ p := by unfold coreSize z; dsimp only; omega
  omega

/-- Polynomial inputs on every rectangle, action and noise cell. -/
theorem polynomial_inputs_costed (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells),
      let n := scale k σ p
      let y := mid z.T j + mid z.R i
      let a := inputs k σ p r j i
      a.1.1.value = poly r y ∧ a.2.1.value = derivPoly r y ∧
      a.1.1.fits (operandBits n) ∧ a.2.1.fits (operandBits n) ∧
      a.1.2 + a.2.2 ≤ 4 * slotCost n := by
  intro z r j i n y a
  obtain ⟨hn,hR,hC,_⟩ := parameters_fit k σ p i
  obtain ⟨_,_,_,hT,hA⟩ := bounds k σ p
  obtain ⟨hm,hl⟩ := rect_bounds k σ p
  let x := inputY hn z j i
  have hx : x.size ≤ 40 := by
    simp only [x, inputY, center, size, lit_size]
    decide
  have he : x.eval.value = y := by
    simp only [x, inputY, eval, Op.run, Word.add_value, y]
    exact congrArg₂ (· + ·) (center_value hn hT hA j) (center_value hn hR hC i)
  have hv := polys_value hn r x hm hl
  rw [he] at hv
  obtain ⟨hu,hu'⟩ := polys_bound hn r x hx hm hl 0 (by decide)
  obtain ⟨hv₁,hv₂⟩ := polys_bound hn r x hx hm hl 1 (by decide)
  refine ⟨?_, ?_, hu, hv₁, ?_⟩
  · simp only [a, inputs, compute, visit_eq]
    exact hv.1
  · simp only [a, inputs, compute, visit_eq]
    exact hv.2
  · exact (Nat.add_le_add hu' hv₂).trans (by rw [← add_mul])

/-- Taylor expansion of the decoder's exponential envelope. -/
def taylor (hn : 6 ≤ n) (x : Formula n) : ℕ → Formula n
  | 0 => lit hn 1
  | j+1 => node .plus (taylor hn x j)
      (node .quotient (power hn (node .minus (lit hn 0) x) (j+1)) (fact hn (j+1)))

theorem taylor_value (hn : 6 ≤ n) (x : Formula n) (j : ℕ) (hj : j ≤ 2*n+1) :
    (taylor hn x j).eval.value = seriesE x.eval.value j := by
  induction j with
  | zero => simp [taylor,lit_value hn 1 (by omega),seriesE]
  | succ j ih =>
    simp only [taylor,eval,Op.run,Word.add_value,Word.div_value,power_value,
      Word.sub_value,lit_value hn 0 (by omega),Nat.cast_zero,zero_sub,
      fact_value hn (j+1) hj,ih (by omega),seriesE]

theorem taylor_size (hn : 6 ≤ n) (x : Formula n) (hx : x.size ≤ 46)
    (j : ℕ) (hj : j ≤ 2*n+1) :
    (taylor hn x j).size ≤ 1+j*(102*n+55) := by
  induction j with
  | zero => simp [taylor,lit_size]
  | succ j ih =>
    have hi := ih (by omega)
    have h := Nat.mul_le_mul_left (j+1) (show 1+x.size+1+1 ≤ 49 by omega)
    simp only [taylor,size,power_size,lit_size,fact_size]
    rw [Nat.succ_mul j (102*n+55)]
    omega

def argument (hn : 6 ≤ n) (H : ℕ) (y : Formula n) :=
  let v := visit (operandBits n) y
  let a := if (MassCost.natWord 0).le v.1 then y else node .minus (lit hn 0) y
  node .times (lit hn H) (node .plus (lit hn 1) a)

theorem argument_spec (hn : 6 ≤ n) (H : ℕ) (hH : H ≤ n) (y : Formula n)
    (hy : y.size ≤ 40) :
    let a := argument hn H y
    a.eval.value = H * (1 + |y.eval.value|) ∧ a.size ≤ 46 := by
  simp only [argument, visit_eq, Word.le_spec, MassCost.natValue, Nat.cast_zero]
  split
  · rename_i h
    simp only [eval, Op.run, Word.mul_value, Word.add_value, lit_value hn H (by omega),
      lit_value hn 1 (by omega), Nat.cast_one, abs_of_nonneg h, size, lit_size, eq_self, true_and]
    omega
  · rename_i h
    simp only [eval, Op.run, Word.mul_value, Word.add_value, Word.sub_value,
      lit_value hn H (by omega), lit_value hn 1 (by omega), Nat.cast_one,
      lit_value hn 0 (by omega), Nat.cast_zero, zero_sub, abs_of_neg (lt_of_not_ge h),
      size, lit_size, eq_self, true_and]
    omega

def envelope (hn : 6 ≤ n) (H : ℕ) (y : Formula n) (q : ℕ) :=
  let a := argument hn H y
  let w := operandBits n
  let b := visit w (taylor hn a (2*q+1))
  let c := visit w (taylor hn a (2*q))
  (MassCost.clamp b.1, c.1,
    (visit w y).2 + b.2 + c.2 + 2*primitiveCost w)

theorem envelope_spec (hn : 6 ≤ n) (H : ℕ) (hH : H ≤ n) (y : Formula n)
    (hy : y.size ≤ 40) (q : ℕ) (hq : q ≤ n) :
    let b := envelope hn H y q
    (b.1.value,b.2.1.value) = expNegBounds (H*(1+|y.eval.value|)) q ∧
    b.1.fits (operandBits n) ∧ b.2.1.fits (operandBits n) ∧ b.2.2 ≤ 5*slotCost n := by
  have hs : 40+1+(2*n+1)*(102*n+55) ≤ formulaSlots n := by
    unfold formulaSlots
    dsimp only
    linarith only [Nat.zero_le n, Nat.zero_le (n^3), Nat.zero_le (n^2)]
  have hf : 1 ≤ formulaSlots n := by omega
  have hw : 0 < operandBits n := by unfold operandBits; positivity
  obtain ⟨he,ha⟩ := argument_spec hn H hH y hy
  let a := argument hn H y
  have h (j : ℕ) (hj : j ≤ 2*n+1) :=
    slot_fits n (taylor hn a j) ((taylor_size hn a ha j hj).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right (102*n+55) hj) 1).trans
        (by rw [add_assoc] at hs; omega)))
  obtain ⟨hb,hb'⟩ := h (2*q+1) (by omega)
  obtain ⟨hc,hc'⟩ := h (2*q) (by omega)
  have hp : primitiveCost (operandBits n) ≤ slotCost n := by
    unfold slotCost
    simpa only [one_mul] using Nat.mul_le_mul_right (primitiveCost (operandBits n)) hf
  simp only [envelope, visit_eq]
  refine ⟨?_, MassCost.clampFits hb hw, hc, ?_⟩
  · simp only [MassCost.clampValue,taylor_value hn _ (2*q+1) (by omega),
      taylor_value hn _ (2*q) (by omega),he,expNegBounds]
  · have hy' := (slot_fits n y (by omega)).2
    unfold a at hb' hc'
    omega


def order (z : Params) (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells) :=
  noiseDegree z.B z.H r (mid z.T j) (mid z.R i) z.d

theorem order_le (z : Params) (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells) :
    order z r j i ≤ degreeMax z := by
  let f := fun i : Fin z.cells => fun j : Fin z.actions =>
    fun r : RectIdx z.m z.l => order z r j i
  let g := fun i : Fin z.cells => fun j : Fin z.actions => Finset.univ.sup (f i j)
  let u := fun i : Fin z.cells => max (orderAt z i) (Finset.univ.sup (g i))
  exact (Finset.le_sup (f := f i j) (Finset.mem_univ r)).trans
    ((Finset.le_sup (f := g i) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (Finset.le_sup (f := u) (Finset.mem_univ i))))

def expInputs (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) :=
  let hn := (parameters_fit k σ p i).1
  let z := params k σ p
  envelope hn z.H (inputY hn z j i) (order z r j i)

theorem exp_inputs_costed (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells),
      let n := scale k σ p
      let y := mid z.T j + mid z.R i
      let b := expInputs k σ p r j i
      (b.1.value,b.2.1.value) = expNegBounds (z.H*(1+|y|)) (order z r j i) ∧
      b.1.fits (operandBits n) ∧ b.2.1.fits (operandBits n) ∧ b.2.2 ≤ 5*slotCost n := by
  intro z r j i n y b
  obtain ⟨hn,hR,hC,_⟩ := parameters_fit k σ p i
  obtain ⟨_,_,_,hT,hA⟩ := bounds k σ p
  let x := inputY hn z j i
  have hx : x.size ≤ 40 := by
    simp only [x, inputY, center, size, lit_size]
    decide
  have he : x.eval.value = y := by
    simp only [x, inputY, eval, Op.run, Word.add_value, y]
    exact congrArg₂ (· + ·) (center_value hn hT hA j) (center_value hn hR hC i)
  have h : n = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
  have h₀ : z.H ≤ coreSize k σ p := by unfold coreSize z; dsimp only; omega
  have hh : z.H ≤ n := by omega
  have ho : order z r j i ≤ n := (order_le z r j i).trans (by omega)
  rw [← he]
  exact envelope_spec hn z.H hh x hx _ ho

/-- Coordinate clipping, interval division, loss and rounding remain
outside the charge. -/
def post (d B : ℕ) (t v A D : ℚ) (b : ℚ × ℚ) :=
  let L := 2*|t+v| + B
  let g := if 0 < b.1 then quotientBounds L A D b.1 b.2 else (-L,L)
  DyadicRounding.lower d (squareBounds t g).1

theorem noise_inputs_costed (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells),
      let n := scale k σ p
      let a := inputs k σ p r j i
      let b := expInputs k σ p r j i
      post z.d z.B (mid z.T j) (mid z.R i) a.1.1.value a.2.1.value
        (b.1.value,b.2.1.value) = (adaptiveData z k σ).h r j i ∧
      a.1.2 + a.2.2 + b.2.2 ≤ 9*slotCost n := by
  intro z r j i n a b
  obtain ⟨ha,hd,_,_,hc⟩ := polynomial_inputs_costed k σ p r j i
  obtain ⟨he,_,_,hf⟩ := exp_inputs_costed k σ p r j i
  constructor
  · unfold a b
    rw [ha,hd,he]
    rfl
  · exact (Nat.add_le_add hc hf).trans (by rw [← add_mul])



/-- Sum the actual charges of both polynomial inputs and the exponential
enclosure over the entire noise table once. -/
def inputCharge (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  ∑ r : RectIdx z.m z.l, ∑ j : Fin z.actions, ∑ i : Fin z.cells,
    let a := inputs k σ p r j i
    a.1.2 + a.2.2 + (expInputs k σ p r j i).2.2

theorem inputCharge_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, inputCharge k σ p ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨C^2+158+29*E, fun p => ?_⟩
  let z := params k σ p
  let n := scale k σ p
  have ha : z.actions ≤ n := (bounds k σ p).2.2.2.2
  have hi : z.cells ≤ n :=
    (parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have hr : Fintype.card (RectIdx z.m z.l) ≤ 2^(C^2*(p+1)^2) := by
    rw [Search.rectangle_count, ← mul_pow, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hC p).1 (hC p).2)
  calc
    inputCharge k σ p ≤ ∑ _r : RectIdx z.m z.l, ∑ _j : Fin z.actions,
        ∑ _i : Fin z.cells, 9 * slotCost n :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun i _ => (noise_inputs_costed k σ p r j i).2
    _ = Fintype.card (RectIdx z.m z.l) * (z.actions * (z.cells * (9*slotCost n))) := by simp
    _ ≤ 2^(C^2*(p+1)^2) * (n * (n * (16 * (2^154*n^27)))) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul ha (Nat.mul_le_mul hi
        (Nat.mul_le_mul (by decide) (slotCost_bound n (scale_pos k σ p)))))
    _ = 2^(C^2*(p+1)^2) * (2^158*n^29) := by ring
    _ ≤ 2^(C^2*(p+1)^2) * (2^158*(2^(E*(p+1)))^29) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _))
    _ = (2:ℕ)^(C^2*(p+1)^2+(158+E*(p+1)*29)) := by rw [pow_add, pow_add, ← pow_mul]
    _ ≤ 2^((C^2+158+29*E)*(p+1)^2) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (E*p^2)])

end Witsenhausen.Numeric.NoiseCost
