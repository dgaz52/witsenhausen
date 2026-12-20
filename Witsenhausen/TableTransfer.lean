module

public import Witsenhausen.ScheduledSolution

@[expose] public section


open MeasureTheory ProbabilityTheory Real Filter Topology
namespace Witsenhausen.Numeric.Answer

noncomputable def first (a : Answer) (σ x : ℝ) : ℝ :=
  (if x / σ ∈ Set.Icc (-(a.R:ℝ)) (a.R:ℝ) then
    ((a.rows[min ⌊(x/σ + a.R) / (2 * a.R / (a.rows.length:ℝ))⌋₊ (a.rows.length-1)]?.getD 0 : ℚ) : ℝ)
   else 0) - x

noncomputable def second (a : Answer) (y : ℝ) : ℝ :=
  -g_c a.B a.H (repCode a.m a.l a.rectangle) y
end Witsenhausen.Numeric.Answer

namespace Witsenhausen.FiniteRule
open RationalTables
set_option linter.concreteInstances false
variable [Family]

noncomputable def tables (k σ : ℝ) (p : ℕ) := (Family.pick k σ p).a

theorem scores (k σ : ℝ) (p : ℕ) :
    score (tables k σ p).data = tableScore k σ p := by
  funext r
  rw [score_eq]
  rfl

theorem values (k σ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    value (tables k σ p).data = vRat k σ p := by
  unfold value vRat
  rw [ite_eq_right (by omega : p ≠ 0), scores]
  rfl

theorem tests (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) :
    passes (tables k σ) p s = true ↔ stageTest k σ p s := by
  by_cases hz : p = 0
  · simp [passes, stageTest,hz]
  unfold passes pass stageTest stageEta
  rw [ite_eq_right hz, decide_eq_true_eq, scores, values k σ p (by omega), ite_eq_right hz]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem choice_eq {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    selectRect (tables k σ) p = selRect k σ p := by
  have e : selectBits (tables k σ) p = selString k σ p := by
    rw [selString_eq_lexSelect hk hs p]
    exact prefixSearch_eq_lexSelect _ _ _ _ _ (tests k σ) p
  unfold selectRect
  rw [e]
  rfl

noncomputable def result (k σ : ℝ) (p : ℕ) :=
  Numeric.solveTables (tables k σ) (BParam σ) (HParam σ) (stageR k σ p) (stageT k σ p) p

theorem second_eq {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    (result k σ p).second = u₂_seq k σ p := by
  unfold result Numeric.solveTables
  rw [choice_eq hk hs]
  rfl

theorem first_eq {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    (result k σ p).first σ = u₁_seq k σ p := by
  funext x
  unfold result Numeric.solveTables
  rw [choice_eq hk hs]
  simp only [Numeric.Answer.first, List.length_ofFn, u₁_seq, rowPolicy]
  split
  · have ht := gridNu_pos k σ p
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; change min _ (gridNu k σ p - 1) < gridNu k σ p; omega),
      List.getElem_ofFn, Option.getD_some]
    have mid_cast (L : ℕ) {n : ℕ} (i : Fin n) :
        (Numeric.mid L i : ℝ) = cellMid L n i := by simp [Numeric.mid,cellMid]
    rw [mid_cast]
    rfl
  · rfl
end Witsenhausen.FiniteRule

