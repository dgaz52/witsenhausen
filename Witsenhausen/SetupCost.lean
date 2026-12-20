module

public import Witsenhausen.SearchExecution
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Generating adaptive Taylor degrees

The initial workspace depends only on the stage parameters. In particular it
does not query the maximum of the degrees to be computed.
-/

namespace Witsenhausen.Numeric.SetupCost
open Bits Bits.Formula CellCost EffortCost MassCost NoiseCost

def ceilWord (w : ℕ) (a : Word) :=
  let v := down w a
  (if a.le (natWord v.1) then v.1 else v.1+1, v.2+primitiveCost w)

theorem ceilWord_spec {w : ℕ} {a : Word} (h : a.fits w) (hw : 0 < w) (ha : 0 ≤ a.value) :
    (ceilWord w a).1 = ⌈a.value⌉₊ ∧ (ceilWord w a).2 = divideCost w + 2*primitiveCost w := by
  obtain ⟨he,_,hc⟩ := down_spec h hw le_rfl
  rw [max_eq_right ha] at he
  simp only [ceilWord,he,hc,Word.le_spec,natValue]
  refine ⟨?_, by omega⟩
  have h₁ := Nat.floor_le ha
  have h₂ := Nat.lt_floor_add_one a.value
  split
  · rename_i hh
    exact le_antisymm (Nat.cast_le (α:=ℚ) |>.mp (h₁.trans (Nat.le_ceil _)))
      (Nat.ceil_le.mpr hh)
  · rename_i hh
    exact le_antisymm (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (lt_of_not_ge hh)))
      (Nat.ceil_le.mpr (by push_cast; exact h₂.le))

def lengthScan (w : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, x =>
    let a := lengthScan w k (x/2)
    (if x=0 then 0 else a.1+1, a.2 + scanCost w)

theorem lengthScan_spec (w k x : ℕ) (hx : x < 2^k) :
    (lengthScan w k x).1 = x.size ∧ (lengthScan w k x).2 = k*scanCost w := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [lengthScan, show x=0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨he,hc⟩ := ih (x/2) (by omega)
    simp only [lengthScan,he,hc,Nat.succ_mul]
    by_cases h : x = 0
    · simp [h]
    rw [ite_eq_right h]
    refine ⟨le_antisymm ?_ ?_, trivial⟩
    · have hp : 0 < x.size := Nat.size_pos.mpr (by omega)
      have hl := Nat.size_le.mp (le_refl x.size)
      have hs : x.size = x.size-1+1 := by omega
      rw [hs,pow_succ] at hl
      have ha : (x/2).size ≤ x.size-1 := Nat.size_le.mpr (by omega)
      omega
    · rw [Nat.size_le,pow_succ]
      have := Nat.size_le.mp (le_refl (x/2).size)
      omega

def precisionWord (w : ℕ) (a : Word) :=
  let b := down w a.inv
  let c := lengthScan w w b.1
  (c.1, b.2 + c.2 + primitiveCost w)

theorem precisionWord_spec {w : ℕ} {a : Word} (h : a.fits w) (hw : 0 < w)
    (ha : 0 < a.value) :
    (precisionWord w a).1 = DyadicRounding.precision a.value ∧
    (precisionWord w a).2 = divideCost w + 2*primitiveCost w + w*scanCost w := by
  obtain ⟨he,hl,hc⟩ := down_spec (Word.inv_fits h) hw le_rfl
  obtain ⟨hs,ht⟩ := lengthScan_spec w w _ hl
  rw [Word.inv_value, max_eq_right (by positivity), ← one_div] at he
  dsimp only [precisionWord]
  rw [hs,ht,hc,he]
  refine ⟨?_,by omega⟩
  have iff' (q : ℕ) : ⌊1/a.value⌋₊ < 2^q ↔ (1:ℚ)/2^q < a.value := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ ha, div_lt_iff₀ (by positivity),
      Nat.cast_pow,Nat.cast_ofNat,mul_comm a.value]
  obtain ⟨ha',hb⟩ := DyadicRounding.precision_spec ha
  exact le_antisymm (Nat.size_le.mpr ((iff' _).mpr ha'))
    (hb _ ((iff' _).mp (Nat.size_le.mp le_rfl)))

def base (z : Params) :=
  6+z.B+z.H+z.R+z.T+z.cells+z.actions+z.m+z.l+z.d+z.H*(1+(z.T+z.R))

theorem base_le (k σ : ℚ) (p : ℕ) :
    base (params k σ p) ≤ 16*(scale k σ p)^2 := by
  let z := params k σ p
  let n := scale k σ p
  have h : n = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
  have hh : z.B+z.H+z.R+z.T+z.m+z.l+z.d ≤ coreSize k σ p := by
    unfold coreSize z; dsimp only; omega
  have hi : z.cells ≤ n := by unfold Params.cells; have := scale_pos k σ p; unfold n at *; omega
  have ha : z.actions ≤ n := (bounds k σ p).2.2.2.2
  have hp : 0 < n := scale_pos k σ p
  have h₁ := Nat.mul_le_mul (show z.H ≤ n by omega) (show 1+(z.T+z.R) ≤ 2*n by omega)
  change base z ≤ 16*n^2
  unfold base
  nlinarith [show 1 ≤ n^2 by nlinarith]

variable {n : ℕ}

def massArg (hn : 6 ≤ n) (a : Formula n) :=
  node .times (lit hn 3) (power hn a 2)

def up (a : Formula n) :=
  let y := visit (operandBits n) a
  let z := ceilWord (operandBits n) y.1
  (z.1, y.2+z.2)

theorem cap (_hn : 6 ≤ n) : 16 ≤ formulaSlots n := by
  unfold formulaSlots
  dsimp only
  omega

theorem width_pos (hn : 6 ≤ n) : 0 < operandBits n :=
  Nat.mul_pos (by have := cap hn; omega) (by omega)

theorem basic (hn : 6 ≤ n) :
    divideCost (operandBits n) + 2*primitiveCost (operandBits n) +
      operandBits n * scanCost (operandBits n) ≤ slotCost n := by
  let w := operandBits n
  have h : divideCost w + w*scanCost w ≤ primitiveCost w := by
    simp only [primitiveCost, divideCost, schoolCost, scanCost, rootCost, gcdCost, repeatCost_eq]
    ring_nf
    omega
  exact le_trans (show divideCost w + 2*primitiveCost w + w*scanCost w ≤ 16*primitiveCost w
    by omega) (Nat.mul_le_mul_right _ (cap hn))

theorem up_spec (hn : 6 ≤ n) (a : Formula n) (hs : a.size ≤ formulaSlots n)
    (ha : 0 ≤ a.eval.value) : (up a).1 = ⌈a.eval.value⌉₊ ∧ (up a).2 ≤ 2*slotCost n := by
  obtain ⟨hf,hc⟩ := slot_fits n a hs
  obtain ⟨he,h⟩ := ceilWord_spec hf (width_pos hn) ha
  simp only [up,visit_eq,he,h]
  rw [two_mul (slotCost n)]
  exact ⟨trivial,Nat.add_le_add hc ((Nat.le_add_right _ _).trans (basic hn))⟩


def prec (a : Formula n) :=
  let y := visit (operandBits n) a
  let z := precisionWord (operandBits n) y.1
  (z.1, y.2+z.2)

theorem prec_spec (hn : 6 ≤ n) (a : Formula n) (hs : a.size ≤ formulaSlots n)
    (ha : 0 < a.eval.value) :
    (prec a).1 = DyadicRounding.precision a.eval.value ∧ (prec a).2 ≤ 2*slotCost n := by
  obtain ⟨hf,hc⟩ := slot_fits n a hs
  obtain ⟨he,h⟩ := precisionWord_spec hf (width_pos hn) ha
  simp only [prec,visit_eq,he,h]
  rw [two_mul (slotCost n)]
  exact ⟨trivial,Nat.add_le_add hc (basic hn)⟩

theorem reserve (hn : 6 ≤ n) : 2000*(n+1)^2 ≤ formulaSlots n := by
  unfold formulaSlots
  dsimp only
  linarith only [hn,Nat.zero_le (n^2),Nat.zero_le (n^3)]

theorem massArg_spec (hn : 6 ≤ n) (a : Formula n) (ha : a.size ≤ 24) :
    (up (massArg hn a)).1 = ⌈3*a.eval.value^2⌉₊ ∧
    (up (massArg hn a)).2 ≤ 2*slotCost n := by
  have h : (massArg hn a).eval.value = 3*a.eval.value^2 := by
    simp only [massArg,eval,Op.run,Word.mul_value,lit_value hn 3 (by omega),power_value]
    norm_num
  have hs : (massArg hn a).size ≤ formulaSlots n := by
    simp only [massArg,size,lit_size,power_size]
    have hpos : 0 < (n+1)^2 := by positivity
    have := reserve hn
    omega
  rw [← h]
  exact up_spec hn _ hs (by rw [h]; positivity)

def massOrder (z : Params) (i : Fin z.cells) :=
  have hn : 6 ≤ base z := by unfold base; omega
  let a := up (massArg hn (left hn z.R z.cells i.val))
  let b := up (massArg hn (right hn z.R z.cells i.val))
  (max a.1 (max b.1 (z.d+6)), a.2+b.2+slotCost (base z))

theorem massOrder_spec (z : Params) (i : Fin z.cells) :
    (massOrder z i).1 = orderAt z i ∧ (massOrder z i).2 ≤ 5*slotCost (base z) := by
  have hn : 6 ≤ base z := by unfold base; omega
  have hr : z.R ≤ base z := by unfold base; omega
  have hc : z.cells ≤ base z := by unfold base; omega
  obtain ⟨ha,h₁⟩ := massArg_spec hn (left hn z.R z.cells i.val)
    (by simp only [left,center,size,lit_size]; decide)
  obtain ⟨hb,h₂⟩ := massArg_spec hn (right hn z.R z.cells i.val)
    (by simp only [right,center,size,lit_size]; decide)
  dsimp only [massOrder]
  constructor
  · rw [ha,hb]
    simp only [left,right,eval,Op.run,Word.sub_value,Word.add_value,Word.div_value,
      center_value hn hr hc i,lit_value hn z.R (by omega),lit_value hn z.cells (by omega),
      orderAt,massDegree]
  · exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) le_rfl).trans (by rw [← add_mul, ← Nat.succ_mul])

def absolute (hn : 6 ≤ n) (a : Formula n) :=
  if (natWord 0).le (visit (operandBits n) a).1 then a else node .minus (lit hn 0) a

theorem abs_value (hn : 6 ≤ n) (a : Formula n) :
    (absolute hn a).eval.value = |a.eval.value| := by
  simp only [absolute,visit_eq,Word.le_spec,natValue,Nat.cast_zero]
  split
  · exact (abs_of_nonneg ‹_›).symm
  · rename_i h
    simp only [eval,Op.run,Word.sub_value,lit_value hn 0 (by omega),Nat.cast_zero,
      zero_sub,abs_of_neg (lt_of_not_ge h)]

theorem abs_size (hn : 6 ≤ n) (a : Formula n) :
    (absolute hn a).size ≤ a.size+2 := by
  unfold absolute
  split
  · omega
  · simp only [size,lit_size]; omega

def half (hn : 6 ≤ n) (u : ℕ) :=
  node .quotient (lit hn 1) (node .times (lit hn 2) (power hn (lit hn 3) u))

theorem half_value (hn : 6 ≤ n) (x : ℚ) :
    (half hn ⌈x⌉₊).eval.value = halfFloor x := by
  simp only [half, eval, Op.run, Word.div_value, Word.mul_value, power_value,
    lit_value hn 1 (by omega), lit_value hn 2 (by omega), lit_value hn 3 (by omega),
    halfFloor]
  norm_num

def target (hn : 6 ≤ n) (B d : ℕ) (t y D a : Formula n) :=
  let L := node .plus (node .times (lit hn 2) (absolute hn y)) (lit hn B)
  let C := node .times (node .times (lit hn 2) (node .plus (absolute hn t) L))
    (node .quotient (absolute hn D) (power hn a 2))
  node .quotient (node .quotient (lit hn 1) (power hn (lit hn 2) d))
    (node .plus C (lit hn 1))

def threshold (B d : ℕ) (t y D a : ℚ) :=
  (1/2^d) / (2*(|t|+(2*|y|+B))*(|D|/a^2)+1)

theorem target_value (hn : 6 ≤ n) (B d : ℕ) (hb : B ≤ n) (t y D a : Formula n) :
    (target hn B d t y D a).eval.value =
      threshold B d t.eval.value y.eval.value D.eval.value a.eval.value := by
  simp only [target, eval, Op.run, Word.div_value, Word.mul_value, Word.add_value,
    abs_value,power_value,lit_value hn 1 (by omega),lit_value hn 2 (by omega),
    lit_value hn B (by omega),threshold]
  norm_num

theorem prec_min (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    DyadicRounding.precision (min a b) =
      max (DyadicRounding.precision a) (DyadicRounding.precision b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, max_eq_left ((DyadicRounding.precision_spec hb).2 _
      ((DyadicRounding.precision_spec ha).1.trans_le h))]
  · rw [min_eq_right h, max_eq_right ((DyadicRounding.precision_spec ha).2 _
      ((DyadicRounding.precision_spec hb).1.trans_le h))]

def orderRun (hn : 6 ≤ n) (B d : ℕ) (t y D x : Formula n) :=
  let e := up x
  let q := up (node .times (lit hn 6) x)
  let a := half hn e.1
  let b := target hn B d t y D a
  let u := prec a
  let v := prec b
  (max q.1 (max u.1 v.1), e.2+q.2+u.2+v.2+12*slotCost n)

theorem orderRun_spec (hn : 6 ≤ n) (B d : ℕ) (hB : B ≤ n) (hd : d ≤ n)
    (t y D x : Formula n) (ht : t.size ≤ 20) (hy : y.size ≤ 40)
    (hD : D.size ≤ 1+(n+1)*(48*n+32)) (hx : x.size ≤ 46)
    (hp : 0 ≤ x.eval.value) (hl : x.eval.value ≤ n) :
    let a := halfFloor x.eval.value
    let b := threshold B d t.eval.value y.eval.value D.eval.value a
    let r := orderRun hn B d t y D x
    r.1 = max ⌈6*x.eval.value⌉₊ (DyadicRounding.precision (min a b)) ∧
    r.2 ≤ 20*slotCost n := by
  intro a b r
  have hs := reserve hn
  have hpos : 0 < (n+1)^2 := by positivity
  obtain ⟨he,he'⟩ := up_spec hn x (by omega) hp
  let f := node .times (lit hn 6) x
  have hf : f.eval.value = 6*x.eval.value := by
    simp only [f,eval,Op.run,Word.mul_value,lit_value hn 6 (by omega)]
    norm_num
  obtain ⟨hq,hq'⟩ := up_spec hn f (by simp only [f,size,lit_size]; omega)
    (by rw [hf]; positivity)
  let A := half hn (up x).1
  have hA : A.eval.value = a := by unfold A; rw [he]; exact half_value _ _
  have hAs : A.size ≤ 2*n+6 := by
    have hu : (up x).1 ≤ n := he.le.trans (Nat.ceil_le.mpr hl)
    simp only [A,half,size,lit_size,power_size]
    omega
  have hAp : 0 < a := halfFloor_pos _
  have hBp : 0 < b := by unfold b threshold; positivity
  have hN : n ≤ (n+1)^2 := le_trans (Nat.le_succ n) (Nat.le_self_pow (by decide) _)
  obtain ⟨hu,hu'⟩ := prec_spec hn A (by omega) (by rw [hA]; exact hAp)
  let T := target hn B d t y D A
  have hT : T.eval.value = b := by
    unfold T
    rw [target_value hn B d hB,hA]
  have hTs : T.size ≤ formulaSlots n := by
    simp only [T,target,size,lit_size,power_size]
    linarith only [hs,ht,hy,hD,hAs,hd,abs_size hn t,abs_size hn y,abs_size hn D,
      Nat.zero_le n,Nat.zero_le (n^2)]
  obtain ⟨hv,hv'⟩ := prec_spec hn T hTs (by rw [hT]; exact hBp)
  rw [hf] at hq
  rw [hA] at hu
  rw [hT] at hv
  rw [prec_min a b hAp hBp]
  refine ⟨congrArg₂ max hq (congrArg₂ max hu hv), ?_⟩
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add he' hq') hu') hv')
    le_rfl).trans (by rw [← add_mul, ← add_mul, ← add_mul, ← add_mul])


def noiseOrder (z : Params) (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells) :=
  have hn : 6 ≤ base z := by unfold base; omega
  let t := center hn z.T z.actions j.val
  let y := inputY hn z j i
  let D := polys hn r y 1
  let x := argument hn z.H y
  let q := orderRun hn z.B z.d t y D.1 x
  (q.1, q.2 + (compute D).2 + (visit (operandBits (base z)) t).2 +
    2*(visit (operandBits (base z)) y).2)

theorem noiseOrder_spec (z : Params) (r : RectIdx z.m z.l)
    (j : Fin z.actions) (i : Fin z.cells) :
    (noiseOrder z r j i).1 = NoiseCost.order z r j i ∧
    (noiseOrder z r j i).2 ≤ 25*slotCost (base z) := by
  let n := base z
  have hn : 6 ≤ n := by unfold n base; omega
  have hR : z.R ≤ n := by unfold n base; omega
  have hT : z.T ≤ n := by unfold n base; omega
  have hA : z.actions ≤ n := by unfold n base; omega
  have hC : z.cells ≤ n := by unfold n base; omega
  have hm : z.m ≤ n := by unfold n base; omega
  have hl : z.l ≤ n := by unfold n base; omega
  have hB : z.B ≤ n := by unfold n base; omega
  have hH : z.H ≤ n := by unfold n base; omega
  have hd : z.d ≤ n := by unfold n base; omega
  let t := center hn z.T z.actions j.val
  let y := inputY hn z j i
  let D := polys hn r y 1
  let x := argument hn z.H y
  have ht : t.size ≤ 20 := by simp only [t,center,size,lit_size]; decide
  have hy : y.size ≤ 40 := by simp only [y,inputY,center,size,lit_size]; decide
  have hD : D.1.size ≤ 1+(n+1)*(48*n+32) := by
    exact (accumulate_bound hn r y hy hl 1 (z.m+1-1) (by decide) (by omega)).1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have et : t.eval.value = mid z.T j := center_value hn hT hA j
  have ey : y.eval.value = mid z.T j + mid z.R i := by
    simp only [y,inputY,eval,Op.run,Word.add_value,center_value hn hT hA j,center_value hn hR hC i]
  have eD : D.1.eval.value = derivPoly r y.eval.value := (polys_value hn r y hm hl).2
  obtain ⟨ex,hx⟩ := argument_spec hn z.H hH y hy
  have hp : 0 ≤ x.eval.value := by unfold x; rw [ex]; positivity
  have hw : x.eval.value ≤ n := by
    unfold x
    rw [ex,ey]
    have he := (abs_add_le _ _).trans (add_le_add (abs_mid_le z.T j) (abs_mid_le z.R i))
    have h' : z.H*(1+(z.T+z.R)) ≤ n := by unfold n base; omega
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (Nat.cast_nonneg z.H)).trans
      (by exact_mod_cast h')
  obtain ⟨hq,hq'⟩ := orderRun_spec hn z.B z.d hB hd t y D.1 x ht hy hD hx hp hw
  constructor
  · refine hq.trans ?_
    unfold x
    rw [ex,eD,ey,et]
    rfl
  · have hc := (polys_bound hn r y hy hm hl 1 (by decide)).2
    have h' := reserve hn
    have hu : 0 < (n+1)^2 := by positivity
    have h₁ := (slot_fits n t (by omega)).2
    have h₂ := (slot_fits n y (by omega)).2
    dsimp only [noiseOrder]
    rw [visit_eq,visit_eq]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq' hc) h₁)
      (Nat.mul_le_mul_left 2 h₂)).trans (by rw [← add_mul,← Nat.succ_mul,← add_mul])


/-- Cache each degree and take the maximum needed for the later workspace.
The reduction reserves one extra slot at every visited index. -/
def setup (z : Params) :=
  let fee := slotCost (base z)
  let m := massOrder z
  let h := noiseOrder z
  (Finset.univ.sup fun i => max (m i).1
      (Finset.univ.sup fun j => Finset.univ.sup fun r => (h r j i).1),
    ∑ i, ((m i).2 + fee + ∑ j, (fee + ∑ r, ((h r j i).2 + fee))))

theorem setup_eq (z : Params) : (setup z).1 = degreeMax z := by
  simp only [setup,(massOrder_spec z _).1,(noiseOrder_spec z _ _ _).1]
  rfl

theorem setup_price (z : Params) :
    let n := base z
    (setup z).2 ≤ Fintype.card (RectIdx z.m z.l) * (2^160*n^29) := by
  intro n
  let R := Fintype.card (RectIdx z.m z.l)
  let F := slotCost n
  have hr : 1 ≤ R := by unfold R; rw [Search.rectangle_count]; exact Nat.one_le_two_pow
  have ha : z.actions ≤ n := by unfold n base; omega
  have hi : z.cells ≤ n := by unfold n base; omega
  have hn : 0 < n := by unfold n base; omega
  have hm (i : Fin z.cells) : (massOrder z i).2 + F ≤ 6*F :=
    (Nat.add_le_add (massOrder_spec z i).2 le_rfl).trans (by rw [← Nat.succ_mul])
  have hh (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells) :
      (noiseOrder z r j i).2 + F ≤ 26*F :=
    (Nat.add_le_add (noiseOrder_spec z r j i).2 le_rfl).trans (by rw [← Nat.succ_mul])
  calc
    _ ≤ ∑ _i : Fin z.cells, (6*F + ∑ _j : Fin z.actions,
        (F + ∑ _r : RectIdx z.m z.l, 26*F)) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add (hm i) (Finset.sum_le_sum fun j _ =>
        Nat.add_le_add le_rfl (Finset.sum_le_sum fun r _ => hh r j i))
    _ = z.cells*(6*F+z.actions*(F+R*(26*F))) := by simp [R]
    _ ≤ n*(6*F+n*(F+R*(26*F))) := Nat.mul_le_mul hi
      (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ ha))
    _ ≤ n*(n*R*(6*F)+n*(R*F+R*(26*F))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_left _ hr) le_rfl)))
    _ = R*(33*n^2*F) := by ring
    _ ≤ R*(64*n^2*(2^154*n^27)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        (slotCost_bound n hn))
    _ = _ := by unfold R; ring

theorem setup_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, (setup (params k σ p)).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨C^2+276+58*E, fun p => ?_⟩
  let z := params k σ p
  have hr : Fintype.card (RectIdx z.m z.l) ≤ 2^(C^2*(p+1)^2) := by
    rw [Search.rectangle_count, ← mul_pow, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hC p).1 (hC p).2)
  have hn : base z ≤ 2^(4+E*(p+1)*2) := by
    rw [pow_add 2 4, pow_mul]
    exact (base_le k σ p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) 2))
  calc
    _ ≤ _ := setup_price z
    _ ≤ 2^(C^2*(p+1)^2) * (2^160*(2^(4+E*(p+1)*2))^29) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    _ = (2:ℕ)^(C^2*(p+1)^2+(160+(4+E*(p+1)*2)*29)) := by
      rw [pow_add 2 (C^2*(p+1)^2), pow_add 2 160, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (E*p^2)])


/-- Reuse one degree table per stage across prefix visits. -/
def charged (k σ : ℚ) (p : ℕ) :=
  let run := SearchExecution.execute k σ p
  (run.1, run.2 + ∑ q ∈ Finset.range (p+1), (setup (params k σ q)).2)

/-- Combined arithmetic bound for all adaptive degrees and the encoded finite
answer. Each stage receives its grid parameters and the bounds used to size
registers. The degree table and its maximum can be reused by the evaluator
by massOrder_spec, noiseOrder_spec and setup_eq. Padding includes the sign
tests and maxima. The charge excludes parameter and horizon generation,
register sizing, indexing and bit extraction, allocation, memory traffic,
control flow, and converting the encoded output into the rational Answer. -/
theorem solver_with_degrees (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p,
      SearchExecution.decode (charged k σ p).1 = solve k σ p ∧
      (charged k σ p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,hA⟩ := SearchExecution.execute_budget k σ hk hs
  obtain ⟨B,hB⟩ := setup_bound k σ hk hs
  refine ⟨A+B+2, fun p => ⟨SearchExecution.execute_eq k σ hk hs p,?_⟩⟩
  let m := (p+1)^2
  have hp : p+1 ≤ 2^m := (Nat.lt_two_pow_self (n:=p+1)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold m; nlinarith))
  have h : ∑ q ∈ Finset.range (p+1), (setup (params k σ q)).2 ≤ 2^m*2^(B*m) := by
    calc
      _ ≤ ∑ _q ∈ Finset.range (p+1), 2^(B*m) := by
        exact Finset.sum_le_sum fun q hq => (hB q).trans
          (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.mem_range.mp hq) _)))
      _ = (p+1)*2^(B*m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  rw [← pow_add] at h
  have ha : A*m ≤ (A+B+1)*m := Nat.mul_le_mul_right _ (by omega)
  have hb : m+B*m ≤ (A+B+1)*m := by rw [add_mul _ 1,add_mul,one_mul]; omega
  have hm : 0 < m := by unfold m; positivity
  calc
    _ ≤ 2^((A+B+1)*m) + 2^((A+B+1)*m) :=
      Nat.add_le_add ((hA p).trans (Nat.pow_le_pow_right (by decide) ha))
        (h.trans (Nat.pow_le_pow_right (by decide) hb))
    _ = 2^((A+B+1)*m+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      change (A+B+1)*m+1 ≤ (A+B+2)*m
      rw [add_mul _ 1,add_mul _ 2,one_mul]
      omega)

end Witsenhausen.Numeric.SetupCost

