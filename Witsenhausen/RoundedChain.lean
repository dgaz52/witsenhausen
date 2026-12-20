module
public import Witsenhausen.ContinuousKnots
public import Witsenhausen.ChainRounding
public import Witsenhausen.ChainDP
@[expose] public section

open MeasureTheory Real
namespace Witsenhausen.ChainCertificate
noncomputable section

def displacements (s : ℕ → ℝ) (i : ℕ) := s i - source 0 i

def code (s : ℕ → ℝ) (z : ℝ) := chainSymbols (1/80) (displacements s) z

theorem code_feasible {s : ℕ → ℝ} (hs : Monotone s) (z : ℝ) :
    ∀ i < 18, 0 ≤ DP.spacing (code s z i) (code s z (i+1)) := by
  apply symbols_feasible (show (0:ℝ) < 1/80 by norm_num)
  intro i _
  unfold displacements source
  push_cast
  linarith [hs (Nat.le_succ i)]

def roundedEffort (r : ℝ) (s : ℕ → ℝ) (z : ℝ) :=
  ∑ i ∈ Finset.range 19, weight r i * symbolEffort (1/80) (code s z i)

theorem roundedEffort_int (r : ℝ) (s : ℕ → ℝ) :
    Integrable (roundedEffort r s) phase := by
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  simp only [code,chainSymbols,encoded_effort]
  exact (rounded_law (show (0:ℝ) < 1/80 by norm_num) (displacements s i)).integrable_comp
    (by norm_num) (fun y => min (y^2/25) ((360*(1/80))^2/25))

theorem roundedEffort_bound (r : ℝ) (s : ℕ → ℝ) :
    (∫ z, roundedEffort r s z ∂phase) ≤
    ∑ i ∈ Finset.range 19, weight r i * (1/25 * (s i - source 0 i)^2 + (1/80)^2/100) := by
  unfold roundedEffort
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have h := overflow_effort (show (0:ℝ) < 1/80 by norm_num) (displacements s) i
    refine h.trans ?_
    unfold displacements
    exact le_of_eq (by ring)
  · intro i _
    apply Integrable.const_mul
    simp only [code,chainSymbols,encoded_effort]
    exact (rounded_law (show (0:ℝ) < 1/80 by norm_num) (displacements s i)).integrable_comp
      (by norm_num) (fun y => min (y^2/25) ((360*(1/80))^2/25))

end
end Witsenhausen.ChainCertificate

