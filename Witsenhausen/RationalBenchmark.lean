module
public import Witsenhausen.RationalCells
public import Witsenhausen.RationalTriple
public import Witsenhausen.RationalMixed
public import Witsenhausen.WeightedDP
public import Witsenhausen.SeparateMoments
@[expose] public section

/-! Two finite rational bounds for the benchmark. Both bounds are valid
without assuming that a numerical evaluation returned a particular answer.
The decimal comparisons are separate arithmetic propositions. -/
namespace Witsenhausen.ChainCertificate.Rational

def tables (r : ℚ) : DP.Tables :=
  ⟨effortQ r,binaryQ r,leftQ squareQ crossQ r,rightQ squareQ crossQ r,mixedQ r⟩

theorem tables_valid (r : ℚ) : EffortBound r (tables r) ∧ InteractionBound r (tables r) := by
  exact ⟨effortQ_bound r (tables r),interaction_of_entries (binaryQ_bound r (tables r))
    (tripleQ_bound squareQ crossQ squareQ_le crossQ_le r (tables r)) (mixedQ_bound r (tables r))⟩

def nodeTables (i : ℕ) := tables (i*(203/6400:ℚ))

theorem nodeTables_valid (i : ℕ) :
    EffortBound (knot (40+i)) (nodeTables i) ∧ InteractionBound (knot (40+i)) (nodeTables i) := by
  rw [show knot (40+i) = ((i*(203/6400:ℚ):ℚ):ℝ) by unfold knot; push_cast; ring]
  exact tables_valid _

def lowerValue : ℚ := lower nodeTables

theorem lowerValue_le : (lowerValue:ℝ) ≤ controlMinCost (1/25) 5 :=
  lower_le nodeTables fun i _ => nodeTables_valid i

theorem lower_of_results
    (h : ∀ i ≤ 40, nodeValue (40+i) ≤ DP.result (nodeTables i)) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_tables nodeTables (fun i _ => (nodeTables_valid i).1)
    (fun i _ => (nodeTables_valid i).2) h

open UpperCertificate.RationalIntegration

theorem finite_bracket :
    (lowerValue:ℝ) ≤ controlMinCost (1/25) 5 ∧
    controlMinCost (1/25) 5 ≤ (separatedTotal:ℝ) :=
  ⟨lowerValue_le,separated_upper⟩

theorem decimal_of_comparisons
    (hl : 0.1561947 < lowerValue) (hu : separatedTotal < 0.166922310114) :
    0.1561947 < controlMinCost (1/25) 5 ∧ controlMinCost (1/25) 5 < 0.166922310114 := by
  have hl' := (Rat.cast_lt (K := ℝ)).mpr hl
  have hu' := (Rat.cast_lt (K := ℝ)).mpr hu
  push_cast at hl' hu'
  exact ⟨hl'.trans_le finite_bracket.1,finite_bracket.2.trans_lt hu'⟩

end Witsenhausen.ChainCertificate.Rational
