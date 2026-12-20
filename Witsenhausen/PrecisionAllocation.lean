module

public import Witsenhausen.RationalBudget

@[expose] public section

/-!
# Precision allocation for single-pair recovery

The cutoff uses an elementary rational upper bound for the exponential
tail. No separation margin or rate of shrinkage of the lists is an input.
-/

open MeasureTheory
namespace Witsenhausen.Numeric
open FiniteRule
set_option linter.concreteInstances false

def controlCap (k σ : ℚ) := capQ k σ 1
def recoveryFactor (k σ : ℚ) : ℚ :=
  8*σ + 4 + (4*controlCap k σ + 2*(ceilQ (2+2*σ):ℚ)) + 1
def cutRadius (k σ ε : ℚ) : ℕ := ceilQ (1 + 48*(recoveryFactor k σ)^2 / ε)
def sampleRadius (k σ ε : ℚ) : ℕ :=
  let R : ℚ := cutRadius k σ ε
  ceilQ (2*σ*R + controlCap k σ + R)
def sampleTolerance (ε : ℚ) : ℚ := min ε 1 / 8
def firstTolerance (k σ ε : ℚ) : ℚ :=
  ε / (4*(1 + 2*(((sampleRadius k σ ε:ℚ)+2*σ)^2)^2))

theorem sampleTolerance_pos {ε : ℚ} (he : 0 < ε) : 0 < sampleTolerance ε := by
  unfold sampleTolerance
  positivity

theorem firstTolerance_pos (k σ : ℚ) {ε : ℚ} (he : 0 < ε) :
    0 < firstTolerance k σ ε := by
  unfold firstTolerance
  positivity

theorem cap_bound {k : ℚ} (hk : 0 < k) (σ : ℚ) :
    Real.sqrt ((DParam σ + 4) / k) ≤ (controlCap k σ:ℝ) := by
  unfold controlCap capQ DParam
  rw [params_B]
  push_cast
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [show 8 + 2*(BParam σ:ℝ)^2 + 4 = 12 + 2*(BParam σ:ℝ)^2 by ring]
  generalize (12 + 2*(BParam σ:ℝ)^2) / (k:ℝ) = t
  nlinarith [sq_nonneg (t + 1/2)]

theorem state_cap {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} (hp : 1 ≤ p) {A : Answer} (hA : A ∈ policyList k σ p) (x : ℝ) :
    |x + A.first σ x| ≤ 2*|x| + controlCap k σ := by
  obtain ⟨s,_,rfl⟩ := (mem_policyList k σ p A).mp hA
  let _ : Family := chosenFamily k σ hk hs
  rw [path_eq k σ hk hs, pathFirst_eq, pathFirst, add_sub_cancel]
  exact (FiniteRule.abs_rowPolicy_le (Rat.cast_pos.mpr hk) (Rat.cast_pos.mpr hs) hp _ _).trans
    (add_le_add_right (cap_bound hk σ) _)

theorem truncation_spec (k σ : ℚ) {ε : ℚ} (he : 0 < ε) :
    let R : ℝ := cutRadius k σ ε
    let K : ℝ := recoveryFactor k σ
    1 ≤ R ∧ 6*K^2 * Real.exp (-R^2/4) ≤ (ε:ℝ)/2 := by
  intro R K
  have he' := (Rat.cast_pos (K := ℝ)).mpr he
  have h : 1 + 48*K^2 / (ε:ℝ) ≤ R := by
    unfold R cutRadius
    rw [ceilQ_cast]
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    exact le_rfl
  have hr : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans h
  have h1 : 48*K^2 ≤ R*(ε:ℝ) := (div_le_iff₀ he').mp (by linarith)
  refine ⟨hr,?_⟩
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hl : R/4 ≤ Real.exp (R^2/4) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  linarith only [h1,mul_le_mul_of_nonneg_left hl he'.le]

theorem sampleRadius_spec (k σ ε : ℚ) :
    2*(σ:ℝ)*cutRadius k σ ε + controlCap k σ + cutRadius k σ ε ≤ (sampleRadius k σ ε:ℝ) := by
  unfold sampleRadius
  dsimp only
  rw [ceilQ_cast]
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  exact le_rfl

theorem tolerance_spec (k σ : ℚ) {ε : ℚ} (he : 0 < ε) {e : ℝ}
    (hd : e < (firstTolerance k σ ε:ℝ)) :
    let R : ℝ := cutRadius k σ ε
    let K : ℝ := recoveryFactor k σ
    let L := ((sampleRadius k σ ε:ℝ) + 2*σ)^2
    e + (2*(sampleTolerance ε:ℝ)^2 + 2*L^2*e + 6*K^2 * Real.exp (-R^2/4)) < (ε:ℝ) := by
  intro R K L
  have hδ : 2*(sampleTolerance ε:ℝ)^2 ≤ (ε:ℝ)/4 := by
    have h := (Rat.cast_pos (K := ℝ)).mpr he
    unfold sampleTolerance
    push_cast
    have hu : 0 < min (ε:ℝ) 1 := by positivity
    nlinarith [min_le_left (ε:ℝ) 1, min_le_right (ε:ℝ) 1]
  unfold firstTolerance at hd
  push_cast at hd
  have h1 : e * (4*(1+2*L^2)) < (ε:ℝ) := (lt_div_iff₀ (by positivity)).mp hd
  linarith only [h1,hδ,(truncation_spec k σ he).2]

end Witsenhausen.Numeric
