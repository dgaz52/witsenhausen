module

public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section


/-!
# Rational arithmetic for Witsenhausen's finite tables

The interface takes the rational entries after rounding. The kernel computes
the noise average before minimizing, returns the least action index in a tie,
and minimizes across all rectangles. The link to the analytic construction
below checks both scores and the selected action.
-/

namespace Witsenhausen.RationalTables

variable {n t m l : ℕ}

structure Data (n t m l : ℕ) where
  ht : 0 < t
  w : Fin n → ℚ
  a : Fin n → Fin t → ℚ
  h : RectIdx m l → Fin t → Fin n → ℚ

variable (d : Data n t m l)

def row (r : RectIdx m l) (i : Fin n) (j : Fin t) : ℚ :=
  d.a i j + ∑ q : Fin n, d.w q * d.h r j q

def policy (r : RectIdx m l) (i : Fin n) : Fin t :=
  action d.ht (row d r i)

def score (r : RectIdx m l) : ℚ :=
  ∑ i : Fin n, d.w i * minimum d.ht (row d r i)

theorem score_eq (r : RectIdx m l) :
    score d r = ∑ i : Fin n, d.w i * row d r i (policy d r i) := by
  simp only [score, policy, action_eq]

def value : ℚ := Finset.univ.inf' (rectIdx_univ_nonempty m l) (score d)

def pass (p : ℕ) (r : RectIdx m l) : Bool :=
  decide (score d r ≤ value d + 8 * ((2 : ℚ) ^ (-(p : ℤ)) / 32))

noncomputable def entries (k σ : ℝ) (p : ℕ) :
    Data (gridNu k σ p) (gridNt k σ p) (stageM k σ p) (stageL k σ p) :=
  ⟨gridNt_pos k σ p, wRat k σ p, aRat k σ p, hRat k σ p⟩

variable (k σ : ℝ) (p : ℕ)

theorem policy_eq_bestRowIdx (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) :
    policy (entries k σ p) r i = bestRowIdx k σ p r i := rfl

theorem score_eq_tableScore (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    score (entries k σ p) r = tableScore k σ p r := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z => wRat k σ p i * z)
  let d := entries k σ p
  exact le_antisymm (minimum_le d.ht (row d r i) (bestRowIdx k σ p r i))
    (by rw [← action_eq]; exact rowScore_bestRowIdx_le k σ p r i _)

theorem value_eq_vRat (hp : 1 ≤ p) : value (entries k σ p) = vRat k σ p := by
  unfold value vRat
  rw [ite_eq_right (by omega : p ≠ 0), funext (score_eq_tableScore k σ p)]

theorem pass_iff (hp : 1 ≤ p) (s : ℕ → Bool) :
    pass (entries k σ p) p (stringToRect k σ p s) = true ↔ stageTest k σ p s := by
  unfold pass stageTest stageEta
  rw [decide_eq_true_eq, score_eq_tableScore, value_eq_vRat k σ p hp,
    ite_eq_right (by omega : p ≠ 0)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

private def exampleTable : Data 2 3 0 1 :=
  ⟨by decide, fun _ => 1/2, fun i j => if i.val = 1 then j.val else 0,
    fun r j q => (r 0).val + (if j.val = 2 then 1 else 0) + q.val⟩

#eval (value exampleTable, policy exampleTable (fun _ => 0) 0, pass exampleTable 1 (fun _ => 1))

end Witsenhausen.RationalTables
