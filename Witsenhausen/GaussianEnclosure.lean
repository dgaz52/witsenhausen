module
public import Witsenhausen.BinaryMidpoint
public import Witsenhausen.MixedTable
public import Witsenhausen.TripleIntegral
@[expose] public section

/-! Rational bounds for nonnegative Gaussian expressions. The exponential
uses range reduction followed by outward rounded squaring. -/
open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate.Rational

structure Box where
  lo : ℚ
  hi : ℚ

def Holds (A : Box) (x : ℝ) := 0 ≤ (A.lo:ℝ) ∧ (A.lo:ℝ) ≤ x ∧ x ≤ (A.hi:ℝ)

def plus (A B : Box) : Box := ⟨A.lo+B.lo,A.hi+B.hi⟩
def times (A B : Box) : Box := ⟨A.lo*B.lo,A.hi*B.hi⟩

variable {A B : Box} {x y : ℝ}

theorem Holds.nonneg (h : Holds A x) : 0 ≤ x := h.1.trans h.2.1

theorem Holds.add (h : Holds A x) (g : Holds B y) : Holds (plus A B) (x+y) := by
  unfold Holds plus
  push_cast
  exact ⟨add_nonneg h.1 g.1,add_le_add h.2.1 g.2.1,add_le_add h.2.2 g.2.2⟩

theorem Holds.mul (h : Holds A x) (g : Holds B y) : Holds (times A B) (x*y) := by
  unfold Holds times
  push_cast
  exact ⟨mul_nonneg h.1 g.1,mul_le_mul h.2.1 g.2.1 g.1 h.nonneg,
    mul_le_mul h.2.2 g.2.2 g.nonneg (h.nonneg.trans h.2.2)⟩

theorem Holds.div (h : Holds A x) (g : Holds B y) (hy : 0 < y) :
    ((A.lo/B.hi:ℚ):ℝ) ≤ x/y := by
  rw [Rat.cast_div]
  exact div_le_div₀ h.nonneg h.2.1 hy g.2.2

def trim (A : Box) : Box :=
  ⟨(⌊A.lo*10^120⌋₊:ℚ)/10^120,(⌈A.hi*10^120⌉₊:ℚ)/10^120⟩

theorem Holds.trimmed (h : Holds A x) : Holds (trim A) x := by
  have h' : 0 ≤ A.lo := Rat.cast_nonneg.mp h.1
  have hl : (trim A).lo ≤ A.lo :=
    (div_le_iff₀ (by norm_num : (0:ℚ)<10^120)).mpr (Nat.floor_le (by positivity))
  have hu : A.hi ≤ (trim A).hi :=
    (le_div_iff₀ (by norm_num : (0:ℚ)<10^120)).mpr (Nat.le_ceil _)
  exact ⟨by unfold trim; dsimp only; positivity,
    (Rat.cast_le.mpr hl).trans h.2.1,h.2.2.trans (Rat.cast_le.mpr hu)⟩

def enclose (x : ℚ) : ℕ → Box
  | 0 => trim ⟨max 0 (1-x),1/(1+x)⟩
  | n+1 => let a := enclose (x/2) n; trim (times a a)

theorem enclose_spec {v : ℚ} (hv : 0 ≤ v) (n : ℕ) : Holds (enclose v n) (exp (-(v:ℝ))) := by
  induction n generalizing v with
  | zero =>
    rw [enclose]
    apply Holds.trimmed
    unfold Holds
    push_cast
    have hp := (Rat.cast_nonneg (K := ℝ)).mpr hv
    refine ⟨le_max_left _ _,max_le (exp_pos _).le (by linarith [add_one_le_exp (-(v:ℝ))]),?_⟩
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (v:ℝ)])
  | succ n ih =>
    have h := ih (v := v/2) (by positivity)
    rw [enclose]
    apply Holds.trimmed
    convert h.mul h using 1
    rw [← exp_add]
    push_cast
    congr 1
    ring

def normal (v : ℚ) := times ⟨0.398942280401432,0.398942280401433⟩ (enclose (v^2/2) 56)

theorem normal_spec (v : ℚ) : Holds (normal v) (gaussianPDFReal 0 1 v) := by
  have hp : Holds ⟨0.398942280401432,0.398942280401433⟩ (√(2*π))⁻¹ := by
    unfold Holds
    dsimp only
    push_cast
    refine ⟨by norm_num,?_,?_⟩
    · rw [← one_div,le_div_iff₀ (by positivity)]
      have hs : √(2*π) ≤ 2.506628274631001 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num,by linarith [pi_lt_d20]⟩
      linarith
    · rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hs : 2.506628274631 ≤ √(2*π) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [pi_gt_d20]
      linarith
  have h := hp.mul (enclose_spec (v := v^2/2) (by positivity) 56)
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,neg_div,normal]
  push_cast at h
  exact h

def weights (r : ℚ) (i : ℕ) := enclose ((r+((i:ℚ)-9)*(203/80))^2/50) 56

theorem weights_spec (r : ℚ) (i : ℕ) : Holds (weights r i) (weight r i) := by
  have h := enclose_spec (v := (r+((i:ℚ)-9)*(203/80))^2/50) (by positivity) 56
  push_cast at h
  unfold weight source
  rw [neg_div]
  exact h

end Witsenhausen.ChainCertificate.Rational
