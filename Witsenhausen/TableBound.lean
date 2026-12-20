module
public import Witsenhausen.KnotSymmetry
public import Witsenhausen.RoundedChain
public import Witsenhausen.PathExpansion
public import Witsenhausen.PhaseIntegral
@[expose] public section

/-!
# From integer tables to continuous knot bounds

Separate the discrete computation, the effort entries and the Gaussian
interaction estimates. The latter are averaged over one common phase.
-/

open MeasureTheory Real
namespace Witsenhausen.ChainCertificate
noncomputable section

def interactions (T : DP.Tables) (a : ℕ → DP.Symbol) : ℝ :=
  ((∑ i ∈ Finset.range 18, DP.interaction T a i : ℕ) : ℝ) / 10^12

theorem interactions_int (T : DP.Tables) (s : ℕ → ℝ) :
    Integrable (fun z => interactions T (code s z)) phase := by
  refine table_integrable (by norm_num : (0:ℝ) < 1/80) (displacements s) (interactions T) ?_
  intro a b hab
  unfold interactions
  rw [Finset.sum_congr (s₂ := Finset.range 18) rfl
    (fun i hi => DP.interaction_congr T a b hab i (Finset.mem_range.mp hi))]

def EffortBound (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ i < 19, ∀ a, (T.effort i a:ℝ) / 10^12 ≤ weight r i * symbolEffort (1/80) a

def floorEffort (r : ℝ) (i : ℕ) (a : DP.Symbol) : ℕ :=
  ⌊weight r i * symbolEffort (1/80) a * 10^12⌋₊

theorem floorEffort_bound (r : ℝ) (T : DP.Tables) :
    EffortBound r {T with effort := floorEffort r} := by
  intro i _ a
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 10^12)).mpr
  have hn : 0 ≤ symbolEffort (1/80) a := by
    unfold symbolEffort
    split <;> positivity
  have hp : 0 < weight r i := exp_pos _
  exact Nat.floor_le (by positivity)

theorem result_bound {r : ℝ} {T : DP.Tables} (he : EffortBound r T)
    {s : ℕ → ℝ} (hs : Monotone s) :
    (DP.result T:ℝ) / 10^12 ≤
    (∑ i ∈ Finset.range 19, weight r i * (1/25 * (s i - source 0 i)^2 + (1/80)^2/100)) +
      ∫ z, interactions T (code s z) ∂phase := by
  refine le_trans ?_ (add_le_add (roundedEffort_bound r s) le_rfl)
  rw [← integral_add (roundedEffort_int r s) (interactions_int T s)]
  have hconst : (∫ _ : ℝ, (DP.result T:ℝ) / 10^12 ∂phase) = (DP.result T:ℝ) / 10^12 := by
    generalize (DP.result T:ℝ) / 10^12 = x
    simp
  rw [← hconst]
  apply integral_mono (integrable_const _) ((roundedEffort_int r s).add (interactions_int T s))
  intro z
  have h := DP.result_le_split T (code s z) (code_feasible hs z)
  have hc := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
    (show (0:ℝ) ≤ 10^12 by norm_num)
  rw [Nat.cast_add,add_div,Nat.cast_sum,Finset.sum_div] at hc
  exact hc.trans (add_le_add (Finset.sum_le_sum fun i hi =>
    he i (Finset.mem_range.mp hi) (code s z i)) le_rfl)

def InteractionBound (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ s : ℕ → ℝ, Monotone s →
    (∫ z, interactions T (code s z) ∂phase) ≤
      (∑ i ∈ Finset.range 19, weight r i * ((1/80)^2/8)) +
        ∫ y, fourDensity (Finset.range 19) (weight r) s 18 y

theorem table_node {j : ℕ} {T : DP.Tables}
    (he : EffortBound (knot j) T) (hi : InteractionBound (knot j) T)
    (hr : nodeValue j ≤ DP.result T) : ordinate j ≤ nodeFloor j := by
  refine le_csInf ⟨0.772, Set.mem_insert _ _⟩ ?_
  rintro v (rfl | ⟨s,hs,rfl⟩)
  · exact ordinate_le j
  apply le_trans _ (le_max_right _ _)
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by norm_num : (0:ℝ) ≤ 10^12)) ?_
  refine (result_bound he hs).trans ?_
  refine (add_le_add le_rfl (hi s hs)).trans_eq ?_
  unfold chainObjective allowance
  rw [← add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lower_of_tables (T : ℕ → DP.Tables)
    (he : ∀ i ≤ 40, EffortBound (knot (40+i)) (T i))
    (hi : ∀ i ≤ 40, InteractionBound (knot (40+i)) (T i))
    (hr : ∀ i ≤ 40, nodeValue (40+i) ≤ DP.result (T i)) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_verified_half_nodes fun i h => table_node (he i h) (hi i h) (hr i h)

theorem lower_with_floor_effort (T : ℕ → DP.Tables)
    (hi : ∀ i ≤ 40, InteractionBound (knot (40+i)) (T i))
    (hr : ∀ i ≤ 40, nodeValue (40+i) ≤
      DP.result {T i with effort := floorEffort (knot (40+i))}) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_tables (fun i => {T i with effort := floorEffort (knot (40+i))})
    (fun i _ => floorEffort_bound _ (T i)) hi hr

end
end Witsenhausen.ChainCertificate

