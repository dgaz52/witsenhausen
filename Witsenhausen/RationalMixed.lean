module

public import Witsenhausen.GaussianEnclosure

@[expose] public section

/-! Rational evaluation of the mixed four-point correction.
Each cell contributes an integer number of units of size 10^(-40).
Only those integers are summed, avoiding products of cell denominators. -/
open ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate.Rational

def mixedNumBox (A B U R : Box) :=
  let dA := times ⟨2,2⟩ A
  let dB := times ⟨2,2⟩ B
  let s := plus A B
  let t := times (times dA B) s
  let u := times (times U B) (plus B dA)
  let v := times (times R A) (plus A dB)
  times (times U R) (plus (plus (plus t u) v) (times (times U R) s))

def mixedDenBox (A B U R : Box) :=
  let s := plus A B
  times (times (times s (plus s U)) (plus s R)) (plus (plus s U) R)

variable {A B U V : Box} {a b u v : ℝ}

theorem mixedNum_spec (ha : Holds A a) (hb : Holds B b) (hu : Holds U u) (hv : Holds V v) :
    Holds (mixedNumBox A B U V) (mixedNumerator a b u v) := by
  have h : Holds ⟨2,2⟩ 2 := by norm_num [Holds]
  have hs := ha.add hb
  have ht := ((h.mul ha).mul hb).mul hs
  have hx := (hu.mul hb).mul (hb.add (h.mul ha))
  have hy := (hv.mul ha).mul (ha.add (h.mul hb))
  exact (hu.mul hv).mul (((ht.add hx).add hy).add ((hu.mul hv).mul hs))

theorem mixedDen_spec (ha : Holds A a) (hb : Holds B b) (hu : Holds U u) (hv : Holds V v) :
    Holds (mixedDenBox A B U V) (mixedDenominator a b u v) := by
  have h := ha.add hb
  exact ((h.mul (h.add hu)).mul (h.add hv)).mul ((h.add hu).add hv)

def mixedCellQ (A B U V : Box) (x P Q m : ℚ) :=
  let l := x/2+m
  let r := x/2-m
  let s := times U (normal (l+P+2/80))
  let t := times V (normal (r+Q+2/80))
  let num := mixedNumBox (times A (normal (l+1/80))) (times B (normal (r+1/80))) s t
  let den := mixedDenBox (times A (normal (l-1/80))) (times B (normal (r-1/80))) s t
  num.lo / den.hi * (x-1/80)^2

private theorem gauss_pos {w : ℝ} (h : 0 < w) (z : ℚ) :
    0 < w * gaussianPDFReal 0 1 z := mul_pos h (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem mixedCellQ_le (ha : Holds A a) (hb : Holds B b) (hu : Holds U u) (hv : Holds V v)
    (pa : 0 < a) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v) (x P Q m : ℚ) :
    (mixedCellQ A B U V x P Q m : ℝ) ≤ mixedCell a b u v x P Q m := by
  let l := x/2+m
  let r := x/2-m
  have hs := hu.mul (normal_spec (l+P+2/80))
  have ht := hv.mul (normal_spec (r+Q+2/80))
  have hn := mixedNum_spec (ha.mul (normal_spec (l+1/80))) (hb.mul (normal_spec (r+1/80))) hs ht
  have hd := mixedDen_spec (ha.mul (normal_spec (l-1/80))) (hb.mul (normal_spec (r-1/80))) hs ht
  have h := hn.div hd (by
    have := gauss_pos pa (l-1/80)
    have := gauss_pos pb (r-1/80)
    have := gauss_pos pu (l+P+2/80)
    have := gauss_pos pv (r+Q+2/80)
    unfold mixedDenominator
    positivity)
  have hc := mul_le_mul_of_nonneg_right h (sq_nonneg ((x:ℝ)-1/80))
  unfold l r at hc
  push_cast at hc
  unfold mixedCellQ
  push_cast
  exact hc

private theorem rounded_le {q : ℚ} {x : ℝ} (h : (q:ℝ) ≤ x) (hx : 0 ≤ x) (k : ℕ) :
    (⌊q*10^k⌋₊:ℝ)/10^k ≤ x := by
  by_cases hq : 0 ≤ q
  · have hl : (⌊q*10^k⌋₊:ℚ)/10^k ≤ q :=
      (div_le_iff₀ (by positivity : (0:ℚ)<10^k)).mpr (Nat.floor_le (by positivity))
    have hf := (Rat.cast_le (K:=ℝ)).mpr hl
    push_cast at hf
    exact hf.trans h
  · have hf : ⌊q*10^k⌋₊ = 0 := Nat.floor_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (by positivity))
    simpa only [hf,Nat.cast_zero,zero_div] using hx

def mixedSumQ (A B U V : Box) (x P Q : ℚ) : ℚ :=
  let z := ∑ j ∈ Finset.range 240,
    ⌊(1/80)*mixedCellQ A B U V x P Q (-3/2+j/80+1/160)*10^40⌋₊
  (z:ℚ)/10^40

theorem mixedSumQ_le (ha : Holds A a) (hb : Holds B b) (hu : Holds U u) (hv : Holds V v)
    (pa : 0 < a) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v) (x P Q : ℚ) :
    (mixedSumQ A B U V x P Q : ℝ) ≤ mixedSum a b u v x P Q := by
  unfold mixedSumQ mixedSum
  dsimp only
  rw [Rat.cast_div,Rat.cast_natCast,Nat.cast_sum,Rat.cast_pow,Rat.cast_ofNat,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  let m : ℚ := -3/2+j/80+1/160
  have hm : (m:ℝ) = -3/2+j/80+1/160 := by unfold m; push_cast; rfl
  rw [← hm]
  apply rounded_le _ _ 40
  · rw [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mixedCellQ_le ha hb hu hv pa pb pu pv x P Q m) (by norm_num)
  · exact mul_nonneg (by norm_num) (mixedCell_nonneg pa pb pu pv _ _ _ _)

def mixedQ (r : ℚ) (i j : ℕ) (p q : DP.Bin) : ℕ :=
  let t := i-1
  ⌊mixedSumQ (weights r t) (weights r (t+1)) (weights r (t-1)) (weights r (t+2))
    (j/80) (binEnd p/80) (binEnd q/80) * 10^12⌋₊

theorem mixedQ_bound (r : ℚ) (T : DP.Tables) :
    MixedEntries r {T with mixed := mixedQ r} := by
  intro i _ _ j _ _ p q
  simp only [mixedQ,Nat.add_sub_cancel,mixedTable]
  have hw (t) : 0 < weight r t := exp_pos _
  apply rounded_le _ _ 12
  · have hl := mixedSumQ_le (weights_spec r i) (weights_spec r (i+1))
      (weights_spec r (i-1)) (weights_spec r (i+2)) (hw _) (hw _) (hw _) (hw _)
      (j/80) (binEnd p/80) (binEnd q/80)
    push_cast at hl
    exact hl
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num)
      (mixedCell_nonneg (hw _) (hw _) (hw _) (hw _) _ _ _ _)

end Witsenhausen.ChainCertificate.Rational
