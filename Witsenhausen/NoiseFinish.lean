module

public import Witsenhausen.NoiseCost

@[expose] public section

/-!
# Noise table postprocessing and total table charges

All comparisons below use signed word comparisons. The computation evaluates
both branches of a selection, giving a fixed upper bound independent of the
clipping decisions. Division on words is total, including in unused branches.
-/
namespace Witsenhausen.Numeric.NoiseFinish

open Bits CellCost EffortCost NoiseCost MassCost

inductive Expr (u : ℕ) where
  | leaf (x : Word) (h : x.fits u)
  | bin (op : Op) (a b : Expr u)
  | pick (a b c d : Expr u)

namespace Expr
variable {u : ℕ}

def size : Expr u → ℕ
  | .leaf .. => 1
  | .bin _ a b => a.size + b.size + 1
  | .pick a b c d => a.size + b.size + c.size + d.size + 1

def run (w : ℕ) : Expr u → Word × ℕ
  | .leaf x _ => (x,0)
  | .bin o a b =>
    let x := a.run w
    let y := b.run w
    (o.run x.1 y.1, x.2+y.2+primitiveCost w)
  | .pick a b c d =>
    let x := a.run w
    let y := b.run w
    let z := c.run w
    let t := d.run w
    (if x.1.le y.1 then z.1 else t.1, x.2+y.2+z.2+t.2+primitiveCost w)

theorem fits (w : ℕ) (e : Expr u) : (e.run w).1.fits (e.size*(u+1)) := by
  induction e with
  | leaf x h => exact widen h (by simp [size])
  | bin o a b ha hb =>
    simp only [run, size, add_mul, one_mul]
    exact widen (o.fit ha hb) (by omega)
  | pick a b c d _ _ hc hd =>
    simp only [run, size, add_mul, one_mul]
    split
    · exact widen hc (by omega)
    · exact widen hd (by omega)

theorem cost (w : ℕ) (e : Expr u) : (e.run w).2 ≤ e.size*primitiveCost w := by
  induction e with
  | leaf => simp [run]
  | bin o a b ha hb =>
    simp only [run, size, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add ha hb) le_rfl
  | pick a b c d ha hb hc hd =>
    simp only [run, size, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) le_rfl

def val (w : ℕ) (e : Expr u) := (e.run w).1.value

def hi (a b : Expr u) := pick a b b a
def lo (a b : Expr u) := pick a b a b
def clip (zero L x : Expr u) := hi (bin .minus zero L) (lo L x)

theorem val_leaf (w : ℕ) (x : Word) (h : x.fits u) : val w (leaf x h) = x.value := rfl
theorem val_add (w : ℕ) (x y : Expr u) :
    val w (bin .plus x y) = val w x + val w y := Word.add_value _ _
theorem val_sub (w : ℕ) (x y : Expr u) :
    val w (bin .minus x y) = val w x - val w y := Word.sub_value _ _
theorem val_mul (w : ℕ) (x y : Expr u) :
    val w (bin .times x y) = val w x * val w y := Word.mul_value _ _
theorem val_div (w : ℕ) (x y : Expr u) :
    val w (bin .quotient x y) = val w x / val w y := Word.div_value _ _

theorem val_pick (w : ℕ) (a b c d : Expr u) :
    val w (pick a b c d) = if val w a ≤ val w b then val w c else val w d := by
  simp only [val, run, Word.le_spec]
  split <;> rename_i h <;> simp only [h, ↓reduceIte]

theorem val_hi (w : ℕ) (a b : Expr u) :
    val w (hi a b) = max (val w a) (val w b) := by
  rw [hi, val_pick, max_def]

theorem val_lo (w : ℕ) (a b : Expr u) :
    val w (lo a b) = min (val w a) (val w b) := by
  rw [lo, val_pick, min_def]

def loss (zero two B t v A D l h : Expr u) :=
  let y := bin .plus t v
  let L := bin .plus (bin .times two (hi y (bin .minus zero y))) B
  let x := bin .quotient D (hi l A)
  let z := bin .quotient D (hi h A)
  let lower := pick l zero (bin .minus zero L) (clip zero L (lo x z))
  let upper := pick l zero L (clip zero L (hi x z))
  let delta := hi zero (hi (bin .minus t upper) (bin .minus lower t))
  bin .times delta delta

theorem loss_value (w : ℕ) (zero two B t v A D l h : Expr u)
    (hz : val w zero = 0) (ht : val w two = 2) :
    let L := 2*|val w t + val w v| + val w B
    let b := if 0 < val w l then
      quotientBounds L (val w A) (val w D) (val w l) (val w h) else (-L,L)
    val w (loss zero two B t v A D l h) = (squareBounds (val w t) b).1 := by
  simp only [loss, clip, val_mul, val_pick, val_sub, val_add, val_div, val_hi, val_lo,
    hz, ht, zero_sub, ← abs_eq_max_neg, squareBounds, quotientBounds, clipped, pow_two]
  rcases le_or_gt (val w l) 0 with h|h
  · simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h)]
  · simp only [ite_eq_left h, ite_eq_right (not_le.mpr h)]

end Expr

structure Block where
  t : Word
  v : Word
  A : Word
  D : Word
  l : Word
  h : Word
  price : ℕ

structure Good (n d B : ℕ) (x : Block) : Prop where
  hd : d ≤ n
  hB : B ≤ n
  t : x.t.fits (operandBits n)
  v : x.v.fits (operandBits n)
  A : x.A.fits (operandBits n)
  D : x.D.fits (operandBits n)
  l : x.l.fits (operandBits n)
  h : x.h.fits (operandBits n)
  price : x.price ≤ 11*slotCost n

def pad (n : ℕ) := operandBits n+n+4
def workspace (n : ℕ) := 16384*(pad n + 1)

variable {n d B : ℕ} {x : Block}

def code (g : Good n d B x) : Expr (pad n) :=
  let w := pad n
  have hw : 0 < w := by unfold w pad; omega
  have hw' : operandBits n ≤ w := by unfold w pad; omega
  have ht := Nat.lt_two_pow_self (n:=w)
  have hb := g.hB
  have hd := g.hd
  let zero := Expr.leaf (natWord 0) (natFits (by omega) hw)
  let two := Expr.leaf (natWord 2) (natFits (by unfold w pad at *; omega) hw)
  let b := Expr.leaf (natWord B) (natFits (by unfold w pad at *; omega) hw)
  let s := Expr.leaf (natWord (2^d)) (natFits (Nat.pow_lt_pow_right (by decide)
    (by unfold w pad; omega)) hw)
  let e := Expr.loss zero two b (.leaf x.t (widen g.t hw')) (.leaf x.v (widen g.v hw'))
    (.leaf x.A (widen g.A hw')) (.leaf x.D (widen g.D hw'))
    (.leaf x.l (widen g.l hw')) (.leaf x.h (widen g.h hw'))
  .bin .times e s

theorem code_size (g : Good n d B x) : (code g).size ≤ 16384 := by
  simp only [code, Expr.loss, Expr.hi, Expr.lo, Expr.clip, Expr.size]
  decide

def lossQ (B : ℕ) (x : Block) :=
  let L := 2*|x.t.value + x.v.value| + B
  let b := if 0 < x.l.value then
    quotientBounds L x.A.value x.D.value x.l.value x.h.value else (-L,L)
  (squareBounds x.t.value b).1

theorem code_value (g : Good n d B x) (w : ℕ) :
    (code g).val w = lossQ B x * 2^d := by
  dsimp only [code]
  rw [Expr.val_mul, Expr.loss_value _ _ _ _ _ _ _ _ _ _
    (by simp [Expr.val_leaf]) (by simp [Expr.val_leaf])]
  simp only [Expr.val_leaf, natValue, Nat.cast_pow, Nat.cast_ofNat, lossQ]

def evalCode (x : Block) (n w : ℕ) (e : Expr (pad n)) :=
  let z := e.run w
  let r := down w z.1
  (r.1, x.price + z.2 + r.2 + primitiveCost w)

private theorem combine (a b c d p : ℕ) (ha : a ≤ 11*c) (hb : b ≤ 16384*p) :
    a+b+(d+p)+p ≤ 11*c + 16386*p + d := by omega

theorem evalCode_spec (g : Good n d B x) (e : Expr (pad n))
    (w : ℕ) (hp : 0 < w) (hs : e.size ≤ 16384) (hu : e.size*(pad n+1) ≤ w)
    (hv : e.val w = lossQ B x * 2^d) :
    let r := evalCode x n w e
    r.1 = ScoreBits.tag d (post d B x.t.value x.v.value x.A.value x.D.value
        (x.l.value,x.h.value)) ∧ r.1 < 2^w ∧
    r.2 ≤ 11*slotCost n + 16386*primitiveCost w + divideCost w := by
  intro r
  have hf : (e.run w).1.fits w :=
    widen (e.fits w) hu
  obtain ⟨ha,hb,hc⟩ := down_spec hf hp le_rfl
  have he : (e.run w).1.value = lossQ B x * 2^d := hv
  have hn : 0 ≤ lossQ B x := by unfold lossQ squareBounds; dsimp only; positivity
  dsimp only [r,evalCode]
  refine ⟨?_, hb, ?_⟩
  · change (down w (e.run w).1).1 = ScoreBits.tag d (DyadicRounding.lower d (lossQ B x))
    rw [ha, he, max_eq_right (by positivity), tag_eq d _ hn]
  · have hz := (e.cost w).trans (Nat.mul_le_mul_right _ hs)
    rw [hc]
    exact combine _ _ _ _ _ g.price hz



def block (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) : Block :=
  let z := params k σ p
  let w := operandBits (scale k σ p)
  let hn := (parameters_fit k σ p i).1
  let t := visit w (center hn z.T z.actions j.val)
  let v := visit w (center hn z.R z.cells i.val)
  let a := inputs k σ p r j i
  let b := expInputs k σ p r j i
  ⟨t.1,v.1,a.1.1,a.2.1,b.1,b.2.1,(a.1.2+a.2.2+b.2.2)+t.2+v.2⟩

theorem center_budget (hn : 6 ≤ n) (R N i : ℕ) :
    let u := visit (operandBits n) (center hn R N i)
    u.1.fits (operandBits n) ∧ u.2 ≤ slotCost n := by
  rw [visit_eq]
  apply slot_fits
  simp only [center, Formula.size, lit_size]
  unfold formulaSlots
  dsimp only
  omega

theorem block_good (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells),
      Good (scale k σ p) z.d z.B (block k σ p r j i) := by
  intro z r j i
  have hn := (parameters_fit k σ p i).1
  have hB : z.B ≤ coreSize k σ p := by unfold coreSize z; dsimp only; omega
  have hs : scale k σ p = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
  have hu := center_budget hn z.T z.actions j.val
  have hv := center_budget hn z.R z.cells i.val
  obtain ⟨_,_,hA,hD,hc⟩ := polynomial_inputs_costed k σ p r j i
  obtain ⟨_,hl,hh,he⟩ := exp_inputs_costed k σ p r j i
  refine ⟨(bounds k σ p).2.2.1, by omega, hu.1, hv.1, hA,hD,hl,hh,?_⟩
  dsimp only [block]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc he) hu.2) hv.2).trans
    (by rw [← add_mul, ← Nat.succ_mul, ← Nat.succ_mul])

theorem block_eq (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells),
      let b := block k σ p r j i
      post z.d z.B b.t.value b.v.value b.A.value b.D.value (b.l.value,b.h.value) =
        (adaptiveData z k σ).h r j i := by
  intro z r j i b
  obtain ⟨hn,hR,hC,_⟩ := parameters_fit k σ p i
  obtain ⟨_,_,_,hT,hA⟩ := bounds k σ p
  simp only [b,block,visit_eq]
  rw [center_value hn hT hA j, center_value hn hR hC i]
  exact (noise_inputs_costed k σ p r j i).1


theorem budget (n : ℕ) (hn : 0 < n) :
    let w := workspace n
    11*slotCost n + 16386*primitiveCost w + divideCost w ≤ 2^252*n^27 := by
  intro w
  have hw : w+1 ≤ 2^36*n^4 := by
    have h := Nat.mul_le_mul (slots_bound n hn) (show n+1 ≤ 2*n by omega)
    have h1 : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
    have h2 : n ≤ n^4 := Nat.le_self_pow (by decide) _
    unfold w workspace pad operandBits
    linarith
  have hp : divideCost w ≤ primitiveCost w := by
    simp only [primitiveCost, divideCost, rootCost, schoolCost, scanCost, gcdCost, repeatCost_eq]
    ring_nf
    omega
  have hd : primitiveCost w ≤ 2^232*n^24 := by
    calc
      _ ≤ 2^16*(2^36*n^4)^6 :=
        (primitiveCost_bound w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
      _ = _ := by ring
  have h1 : n^24 ≤ n^27 := Nat.pow_le_pow_right hn (by decide)
  linarith [slotCost_bound n hn]

def noise (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) :=
  evalCode (block k σ p r j i) (scale k σ p) (workspace (scale k σ p)) (code (block_good k σ p r j i))

theorem noise_tag_costed (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells),
      let n := scale k σ p
      let b := noise k σ p r j i
      b.1 = ScoreBits.tag z.d ((adaptiveData z k σ).h r j i) ∧
      (b.1:ℚ) / 2^z.d = (adaptiveData z k σ).h r j i ∧
      b.1 < 2^(workspace n) ∧ b.2 ≤ 2^252*n^27 := by
  intro z r j i n b
  have g := block_good k σ p r j i
  have h := evalCode_spec g (code g) (workspace n) (by unfold workspace; positivity)
    (code_size g) (Nat.mul_le_mul_right _ (code_size g)) (code_value g _)
  have ht : b.1 = ScoreBits.tag z.d ((adaptiveData z k σ).h r j i) := by
    rw [← block_eq k σ p r j i]
    exact h.1
  refine ⟨ht, ?_, h.2.1, h.2.2.trans (budget n (scale_pos k σ p))⟩
  rw [ht, ScoreBits.noise_tag, mul_div_cancel_right₀ _ (by positivity)]



def tableCharge (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  ∑ r : RectIdx z.m z.l, ∑ j : Fin z.actions, ∑ i : Fin z.cells,
    (noise k σ p r j i).2
theorem tableCharge_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, tableCharge k σ p ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨C^2+252+29*E, fun p => ?_⟩
  let z := params k σ p
  let n := scale k σ p
  have ha : z.actions ≤ n := (bounds k σ p).2.2.2.2
  have hi : z.cells ≤ n :=
    (parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have hr : Fintype.card (RectIdx z.m z.l) ≤ 2^(C^2*(p+1)^2) := by
    rw [Search.rectangle_count, ← mul_pow, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hC p).1 (hC p).2)
  calc
    tableCharge k σ p ≤ ∑ _r : RectIdx z.m z.l, ∑ _j : Fin z.actions,
        ∑ _i : Fin z.cells, 2^252*n^27 :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun i _ => (noise_tag_costed k σ p r j i).2.2.2
    _ = Fintype.card (RectIdx z.m z.l) * (z.actions * (z.cells * (2^252*n^27))) := by simp
    _ ≤ 2^(C^2*(p+1)^2) * (n * (n * (2^252*n^27))) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul ha (Nat.mul_le_mul hi
        le_rfl))
    _ = 2^(C^2*(p+1)^2) * (2^252*n^29) := by ring
    _ ≤ 2^(C^2*(p+1)^2) * (2^252*(2^(E*(p+1)))^29) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _))
    _ = (2:ℕ)^(C^2*(p+1)^2+(252+E*(p+1)*29)) := by rw [pow_add, pow_add, ← pow_mul]
    _ ≤ 2^((C^2+252+29*E)*(p+1)^2) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (E*p^2)])


/-- The charge for one evaluation of each of the three adaptive tables.
The stage schedule, degree computations and subsequent search are separate. -/
def stageCharge (k σ : ℚ) (p : ℕ) :=
  MassCost.tableCharge k σ p + EffortCost.tableCharge k σ p + tableCharge k σ p

theorem stageCharge_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, stageCharge k σ p ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,ha⟩ := MassCost.tableCharge_linear_exponent k σ hk hs
  obtain ⟨B,hb⟩ := EffortCost.tableCharge_linear_exponent k σ hk hs
  obtain ⟨C,hc⟩ := tableCharge_bound k σ hk hs
  let D := A+B+C
  refine ⟨2+D, fun p => ?_⟩
  have hx : p+1 ≤ (p+1)^2 := by nlinarith
  have h₁ := (ha p).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul (show A ≤ D by unfold D; omega) hx))
  have h₂ := (hb p).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul (show B ≤ D by unfold D; omega) hx))
  have h₃ := (hc p).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show C ≤ D by unfold D; omega)))
  calc
    _ ≤ 2^(2+D*(p+1)^2) := by unfold stageCharge; rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Witsenhausen.Numeric.NoiseFinish
