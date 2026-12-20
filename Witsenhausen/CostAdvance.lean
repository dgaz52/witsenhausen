module

public import Witsenhausen.CostExtension

@[expose] public section

/-!
# Gaussian mass tags from bounded word operations

Only the odd moment and the upper Machin sum affect the lower endpoint.
The evaluator omits the unused endpoint. Shifting a word by a power of two
uses a single padded shift and multiplication allowance.
-/
namespace Witsenhausen.Numeric.MassCost
open Bits CellCost EffortCost

def natWord (a : ℕ) : Word := ⟨a,1,by decide⟩

@[simp] theorem natValue (a : ℕ) : (natWord a).value = a := by
  simp [natWord, Word.value]

theorem natFits {a w : ℕ} (h : a < 2^w) (hw : 0 < w) : (natWord a).fits w := by
  have hl : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
  simpa [natWord, Word.fits] using And.intro h hl

theorem widen {a : Word} {u w : ℕ} (h : a.fits u) (hw : u ≤ w) : a.fits w :=
  let l := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  ⟨h.1.trans_le l, h.2.trans_le l⟩

def clamp (a : Word) := if (natWord 0).le a then a else natWord 0

theorem clampValue (a : Word) : (clamp a).value = max 0 a.value := by
  simp only [clamp, Word.le_spec, natValue, Nat.cast_zero]
  split
  · exact (max_eq_right ‹_›).symm
  · simp [max_eq_left (le_of_not_ge ‹_›)]

theorem clampFits {a : Word} {w : ℕ} (h : a.fits w) (hw : 0 < w) :
    (clamp a).fits w := by
  unfold clamp
  split
  · exact h
  · exact natFits (by positivity) hw

def shift (a : Word) (j : ℕ) := a.mul (natWord (2^j))

theorem shiftFits {a : Word} {L j w : ℕ} (ha : a.fits L) (hw : L+j < w) :
    (shift a j).fits w := by
  have h : 2^j < (2:ℕ)^(j+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  exact widen (Word.mul_fits ha (natFits h (by omega))) (by omega)

def digits (w : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | m+1, a =>
    let z := digits w m (a/4)
    let r := 2*z.1
    (if (r+1)*(r+1) ≤ a then r+1 else r, z.2 + (schoolCost w + 4*scanCost w))

theorem digits_eq (w m a : ℕ) :
    digits w m a = (root m a, repeatCost (schoolCost w + 4*scanCost w) m) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [digits, root, repeatCost, ih]

def down (w : ℕ) (a : Word) :=
  let x := clamp a
  let u := restore w w x.num.natAbs x.den.natAbs
  (u.1.1, u.2 + primitiveCost w)

theorem down_spec {a : Word} {u w : ℕ} (ha : a.fits u) (hu : 0 < u) (hw : u ≤ w) :
    (down w a).1 = ⌊max 0 a.value⌋₊ ∧ (down w a).1 < 2^u ∧
    (down w a).2 = divideCost w + primitiveCost w := by
  let x := clamp a
  have hx : x.fits u := clampFits ha hu
  have hv : x.value = max 0 a.value := clampValue a
  have hp := Int.natAbs_pos.mpr x.nz
  have he : x.value = (x.num.natAbs:ℚ) / x.den.natAbs := by
    rw [← abs_of_nonneg (show 0 ≤ x.value by rw [hv]; exact le_max_left _ _), Word.value, abs_div]
    simp
  dsimp only [down]
  rw [restore_eq, divide_eq _ _ _ (widen hx hw).1 hp, ← hv, he, floor_ratio _ _ hp]
  exact ⟨rfl, (Nat.div_le_self _ _).trans_lt hx.1, rfl⟩

def radius (n : ℕ) := operandBits n + 2*n + 4

def normal (w q : ℕ) (t : Word) :=
  let a := down w (shift t (1+q+q))
  let r := digits w w a.1
  (r.1, a.2 + r.2 + primitiveCost w)

theorem normal_spec {n q : ℕ} {t : Word} (ht : t.fits (operandBits n)) (hq : q ≤ n) :
    let w := 2*radius n
    let r := normal w q t
    (r.1:ℚ) / 2^q = sqrtFloor (2*t.value) q ∧ r.1 < 2^(radius n) ∧
    r.2 = divideCost w + primitiveCost w + rootCost w + primitiveCost w := by
  intro w r
  have h := shiftFits (j:=1+q+q) (w:=radius n) ht (by unfold radius; omega)
  obtain ⟨he,hl,hc⟩ := down_spec h (by unfold radius; omega) (show radius n ≤ w by unfold w; omega)
  have ha := hl.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show radius n ≤ w by unfold w; omega)).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) w))
  unfold r normal
  dsimp only
  rw [digits_eq, root_eq _ _ ha, hc]
  refine ⟨?_, (Nat.sqrt_le_self _).trans_lt hl, rfl⟩
  rw [he]
  have hv : (shift t (1+q+q)).value = 2*t.value * (2^q:ℚ)^2 := by
    simp only [shift, Word.mul_value, natValue, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add, pow_add]
    ring
  rw [hv, sqrtFloor]
  generalize 2*t.value * (2^q:ℚ)^2 = x
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx]
  · rw [max_eq_left hx, Nat.floor_of_nonpos hx]
    simp



def quotient (q d r : ℕ) (v : Word) :=
  (shift v (q+d)).div (natWord (r+1))

theorem quotient_value (q d r : ℕ) (v : Word) :
    (quotient q d r v).value =
      (v.value / ((r:ℚ)/2^q + 1/2^q)) * 2^d := by
  simp only [quotient, shift, Word.div_value, Word.mul_value, natValue, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [← add_div, div_div_eq_mul_div, pow_add]
  ring

def finishTag (n q d : ℕ) (v t : Word) :=
  let w := 2*radius n
  let r := normal w q t
  let b := down w (quotient q d r.1 v)
  (b.1, r.2 + b.2 + 3*primitiveCost w)

private theorem sum_eq (d p r : ℕ) : d+p+r+p+(d+p)+3*p ≤ 6*p + 2*d + r := by omega

set_option maxHeartbeats 120000 in
theorem finishTag_spec {n q d : ℕ} {v t : Word} (hv : v.fits (operandBits n))
    (ht : t.fits (operandBits n)) (hq : q ≤ n) (hd : d ≤ n) :
    let a := max 0 (v.value / (sqrtFloor (2*t.value) q + 1 / 2^q))
    let w := 2*radius n
    let b := finishTag n q d v t
    b.1 = ScoreBits.tag d (DyadicRounding.lower d a) ∧ b.1 < 2^w ∧
      b.2 ≤ 6*primitiveCost w + 2*divideCost w + rootCost w := by
  intro a w b
  dsimp only [b, finishTag]
  let r := normal w q t
  obtain ⟨he,hl,hc⟩ := normal_spec ht hq
  have hr : r.1+1 < 2^(radius n+1) := by
    have hp : 1 < (2:ℕ)^radius n := one_lt_pow₀ (by decide) (by unfold radius; omega)
    change r.1 < 2^radius n at hl
    rw [pow_succ]
    omega
  have hf : (quotient q d r.1 v).fits w := by
    have h := shiftFits (j:=q+d) (w:=radius n-1) hv (by unfold radius; omega)
    exact widen (Word.div_fits h (natFits hr (by omega))) (by unfold w radius; omega)
  obtain ⟨hf₁,hf₂,hf₃⟩ := down_spec hf (by unfold w radius; omega) le_rfl
  refine ⟨?_, hf₂, ?_⟩
  · change (down w (quotient q d r.1 v)).1 = _
    change (r.1:ℚ) / 2^q = _ at he
    rw [hf₁, quotient_value, he]
    rw [tag_eq d a (le_max_left _ _)]
    unfold a
    rw [max_mul_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 2^d), zero_mul]
  · change r.2 + (down w (quotient q d r.1 v)).2 + 3*primitiveCost w ≤ _
    change r.2 = divideCost w + primitiveCost w + rootCost w + primitiveCost w at hc
    rw [hf₃, hc]
    exact sum_eq _ _ _

theorem charge_bound (n : ℕ) (hn : 0 < n) :
    let w := 2*radius n
    slotCost n + (6*primitiveCost w + 2*divideCost w + rootCost w) ≤ 2^160*n^27 := by
  intro w
  have h := slots_bound n hn
  have hw : w+1 ≤ 2^21*n^4 := by
    have h' := Nat.mul_le_mul h (show n+1 ≤ 2*n by omega)
    have h1 : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
    have h2 : n ≤ n^4 := Nat.le_self_pow (by decide) _
    unfold w radius operandBits
    linarith
  have hp : 2*divideCost w + rootCost w ≤ primitiveCost w := by
    simp only [primitiveCost, divideCost, rootCost, schoolCost, scanCost, gcdCost, repeatCost_eq]
    ring_nf
    omega
  have hd : primitiveCost w ≤ 2^142*n^24 := by
    calc
      _ ≤ 2^16*(2^21*n^4)^6 :=
        (primitiveCost_bound w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
      _ = _ := by ring
  have h1 : n^24 ≤ n^27 := Nat.pow_le_pow_right hn (by decide)
  linarith [slotCost_bound n hn]

def mass (k σ : ℚ) (p : ℕ) (i : Fin (params k σ p).cells) :=
  let z := params k σ p
  let n := scale k σ p
  let hn := (parameters_fit k σ p i).1
  let q := orderAt z i
  let v := visit (operandBits n) (moment hn z.R z.cells i.val (2*q+1))
  let t := visit (operandBits n) (machin hn (2*q) (2*q+1))
  let b := finishTag n q z.d v.1 t.1
  (b.1, v.2 + t.2 + b.2)

/-- Each Gaussian cell mass of the actual solver, including normalization,
nonnegative clipping and final dyadic rounding. The stage parameters and
truncation degree are supplied as inputs. -/
theorem mass_tag_costed (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ i : Fin z.cells,
      let n := scale k σ p
      let b := mass k σ p i
      b.1 = ScoreBits.tag z.d ((adaptiveData z k σ).w i) ∧
      (b.1:ℚ) / 2^z.d = (adaptiveData z k σ).w i ∧
      b.1 < 2^(2*radius n) ∧ b.2 ≤ 2^160*n^27 := by
  intro z i n b
  obtain ⟨he,_,hv,_,ht,hc⟩ := mass_entry_costed k σ p i
  obtain ⟨he',hf,hb⟩ := finishTag_spec hv ht (parameters_fit k σ p i).2.2.2
    (bounds k σ p).2.2.1
  have htag : b.1 = ScoreBits.tag z.d ((adaptiveData z k σ).w i) := by
    simp only [b, mass, visit_eq]
    rw [← he]
    dsimp only [finish]
    exact he'
  refine ⟨htag, ?_, ?_, ?_⟩
  · rw [htag, ScoreBits.weight_tag, mul_div_cancel_right₀ _ (by positivity)]
  · simp only [b, mass, visit_eq]
    exact hf
  · simp only [b, mass, visit_eq]
    refine le_trans (Nat.add_le_add ?_ hb) (charge_bound n (scale_pos k σ p))
    exact le_trans (Nat.add_le_add (Nat.le_add_left _ _) le_rfl)
      ((Nat.add_le_add_right (Nat.le_add_right _ _) _).trans hc)


def tableCharge (k σ : ℚ) (p : ℕ) :=
  ∑ i : Fin (params k σ p).cells, (mass k σ p i).2

theorem tableCharge_linear_exponent (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, tableCharge k σ p ≤ 2^(K*(p+1)) := by
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨160+28*E, fun p => ?_⟩
  let z := params k σ p
  let n := scale k σ p
  have hC : z.cells ≤ n :=
    (parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  calc
    tableCharge k σ p ≤ ∑ _i : Fin z.cells, 2^160*n^27 :=
      Finset.sum_le_sum fun i _ => (mass_tag_costed k σ p i).2.2.2
    _ = z.cells * (2^160*n^27) := by simp
    _ ≤ n * (2^160*n^27) := Nat.mul_le_mul_right _ hC
    _ = 2^160 * n^28 := by ring
    _ ≤ 2^160 * (2^(E*(p+1)))^28 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _)
    _ = (2:ℕ)^(160+E*(p+1)*28) := by rw [pow_add, ← pow_mul]
    _ ≤ 2^((160+28*E)*(p+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Witsenhausen.Numeric.MassCost
