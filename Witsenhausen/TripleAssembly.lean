module
public import Witsenhausen.TripleMass

@[expose] public section

/-!
# From local table entries to the benchmark lower bound

The triple tables are indexed by the vertex at the right end of the
current edge in one-based numbering. The left entry uses the current
gap as its main gap. The right entry reverses the orientation and uses
the preceding gap. An overflow in either gap disables both entries.
-/

open MeasureTheory ProbabilityTheory Real Filter
namespace Witsenhausen.ChainCertificate
noncomputable section

def leftValue (r : ℝ) (i : ℕ) (x z : ℝ) :=
  max 0 (tripleEntry (weight r (i-1)) (weight r i) (weight r (i+1)) x z)

def rightValue (r : ℝ) (i : ℕ) (x z : ℝ) :=
  max 0 (tripleEntry (weight r (i+1)) (weight r i) (weight r (i-1)) x z)

def TripleEntries (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 17 → ∀ g : ℕ, g ≤ 140 → ∀ t : ℕ, t ≤ 720 →
    (T.left (i+1) g t:ℝ)/10^12 ≤ leftValue r i (t/80) (g/80) ∧
    (T.right (i+1) g t:ℝ)/10^12 ≤ rightValue r i (t/80) (g/80)

def floorLeft (r : ℝ) (i g t : ℕ) := ⌊leftValue r (i-1) (t/80) (g/80)*10^12⌋₊
def floorRight (r : ℝ) (i g t : ℕ) := ⌊rightValue r (i-1) (t/80) (g/80)*10^12⌋₊

theorem floorTriple_bound (r : ℝ) (T : DP.Tables) :
    TripleEntries r {T with left := floorLeft r, right := floorRight r} := by
  intro i _ _ g _ t _
  simp only [floorLeft,floorRight,Nat.add_sub_cancel]
  constructor <;> apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr <;>
    exact Nat.floor_le (mul_nonneg (le_max_left _ _) (by norm_num))

def shiftedGap (s : ℕ → ℝ) (i : ℕ) :=
  roundedGap (1/80) 203 (displacements s i) (displacements s (i+1))

theorem shiftedGap_law (s : ℕ → ℝ) (i : ℕ) :
    MeshLaw (1/80) (gap s i) (shiftedGap s i) := by
  have he : (↑(203:ℕ):ℝ)*(1/80)+displacements s (i+1)-displacements s i = gap s i := by
    unfold displacements source gap
    push_cast
    ring
  rw [← he]
  exact gap_law (by norm_num) _ _ _

theorem shiftedGap_spacing {s : ℕ → ℝ} (hs : Monotone s) (z : ℝ) {i : ℕ} (hi : i < 18)
    (hx : scaledSpacing s z i ≤ 720) :
    ((scaledSpacing s z i).toNat:ℝ)/80 = shiftedGap s i z := by
  have hn : 0 ≤ scaledSpacing s z i := code_feasible hs z i hi
  have h' : ((scaledSpacing s z i).toNat:ℝ) = (scaledSpacing s z i:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [h']
  unfold scaledSpacing DP.spacing at hx ⊢
  split at hx
  · omega
  next h =>
    rw [ite_eq_right h]
    unfold shiftedGap
    rw [regular_gap _ _ _ _ (not_or.mp h).1 (not_or.mp h).2]
    unfold code
    push_cast
    ring

def orientationSum (r : ℝ) (s : ℕ → ℝ) (j : ℕ) (z : ℝ) :=
  leftValue r (j+1) (shiftedGap s (j+1) z) (shiftedGap s j z) +
  rightValue r (j+1) (shiftedGap s j z) (shiftedGap s (j+1) z)

theorem orientationSum_int (r : ℝ) (s : ℕ → ℝ) (j : ℕ) :
    Integrable (orientationSum r s j) phase :=
  (mesh_pair_integrable (shiftedGap_law s (j+1)) (shiftedGap_law s j) (leftValue r (j+1))).add
    (mesh_pair_integrable (shiftedGap_law s j) (shiftedGap_law s (j+1)) (rightValue r (j+1)))

theorem orientationSum_bound (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) (j : ℕ) :
    (∫ z, orientationSum r s j z ∂phase) ≤
      (∫ y, forward r s (j+1) y) + ∫ y, reflected r s (j+1) y := by
  have hg (i) : 0 ≤ gap s i := sub_nonneg.mpr (hs (Nat.le_succ _))
  have hw (i) : 0 < weight r i := exp_pos _
  unfold orientationSum
  rw [integral_add
    (mesh_pair_integrable (shiftedGap_law s (j+1)) (shiftedGap_law s j) (leftValue r (j+1)))
    (mesh_pair_integrable (shiftedGap_law s j) (shiftedGap_law s (j+1)) (rightValue r (j+1)))]
  exact add_le_add
    (tripleEntry_average (hw j).le (hw (j+1)) (hw (j+2)) (hg (j+1)) (hg j)
      (shiftedGap_law s (j+1)) (shiftedGap_law s j))
    (tripleEntry_average (hw (j+2)).le (hw (j+1)) (hw j) (hg j) (hg (j+1))
      (shiftedGap_law s j) (shiftedGap_law s (j+1)))

theorem triple_step {r : ℝ} {T : DP.Tables} (h : TripleEntries r T)
    {s : ℕ → ℝ} (hs : Monotone s) (z : ℝ) {j : ℕ} (hj : j < 17) :
    (DP.triple T (j+2) (scaledSpacing s z j) (scaledSpacing s z (j+1)):ℝ) / 10^12 ≤
      orientationSum r s j z := by
  unfold orientationSum DP.triple
  have hl : 0 ≤ leftValue r (j+1) (shiftedGap s (j+1) z) (shiftedGap s j z) := le_max_left _ _
  have hr : 0 ≤ rightValue r (j+1) (shiftedGap s j z) (shiftedGap s (j+1) z) := le_max_left _ _
  split
  next hclip =>
    rw [Nat.cast_add,add_div]
    have ht := shiftedGap_spacing hs z (show j+1 < 18 by omega) hclip.2.1
    have hg := shiftedGap_spacing hs z (show j < 18 by omega) hclip.2.2
    apply add_le_add
    · split
      next hb =>
        rw [← ht,← hg]
        exact (h (j+1) (by omega) (by omega) _ (by omega) _ (by omega)).1
      next => simpa using hl
    · split
      next hb =>
        rw [← ht,← hg]
        exact (h (j+1) (by omega) (by omega) _ (by omega) _ (by omega)).2
      next => simpa using hr
  next => simpa using add_nonneg hl hr

theorem tripleBound_of_entries {r : ℝ} {T : DP.Tables} (h : TripleEntries r T) :
    TripleBound r T := by
  intro s hs
  apply le_trans _ (oriented_integrals r hs)
  have hi := integrable_finsetSum (Finset.range 17)
    (fun j _ => orientationSum_int r s j)
  refine le_trans (integral_mono (tripleInteractions_int T s) hi ?_) ?_
  · intro z
    change tripleInteractions T (code s z) ≤ ∑ j ∈ Finset.range 17, orientationSum r s j z
    unfold tripleInteractions
    rw [Finset.sum_range_succ' _ 17]
    have he : ∀ x y, DP.triple T 1 x y = 0 := by intro x y; simp [DP.triple]
    simp only [zero_add,he,add_zero,Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun j hj => triple_step h hs z (Finset.mem_range.mp hj)
  · rw [integral_finsetSum _ (fun j _ => orientationSum_int r s j)]
    exact Finset.sum_le_sum fun j _ => orientationSum_bound r hs j

theorem interaction_of_entries {r : ℝ} {T : DP.Tables} (hb : BinaryBound r T)
    (ht : TripleEntries r T) (hm : MixedEntries r T) : InteractionBound r T :=
  interaction_of_components hb (tripleBound_of_entries ht) (mixedBound_of_entries hm)

def exactTables (r : ℝ) : DP.Tables :=
  ⟨floorEffort r, floorBinary r, floorLeft r, floorRight r, floorMixed r⟩

theorem exactTables_valid (r : ℝ) :
    EffortBound r (exactTables r) ∧ InteractionBound r (exactTables r) :=
  ⟨floorEffort_bound r (exactTables r),interaction_of_entries
    (floorBinary_bound r (exactTables r)) (floorTriple_bound r (exactTables r))
    (floorMixed_bound r (exactTables r))⟩

/-- The analytic comparison leaves only the finite numerical comparisons
against the exact downward-rounded tables. -/
theorem lower_of_exact_tables
    (hr : ∀ i ≤ 40, nodeValue (40+i) ≤ DP.result (exactTables (knot (40+i)))) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_tables (fun i => exactTables (knot (40+i)))
    (fun _ _ => (exactTables_valid _).1) (fun _ _ => (exactTables_valid _).2) hr

/-- A certificate may use any integer entries satisfying the local upper
bounds. This allows strictly conservative rational approximations. -/
theorem lower_of_entries (T : ℕ → DP.Tables)
    (he : ∀ i ≤ 40, EffortBound (knot (40+i)) (T i))
    (hb : ∀ i ≤ 40, BinaryBound (knot (40+i)) (T i))
    (ht : ∀ i ≤ 40, TripleEntries (knot (40+i)) (T i))
    (hm : ∀ i ≤ 40, MixedEntries (knot (40+i)) (T i))
    (hr : ∀ i ≤ 40, nodeValue (40+i) ≤ DP.result (T i)) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_tables T he
    (fun i h => interaction_of_entries (hb i h) (ht i h) (hm i h)) hr

end
end Witsenhausen.ChainCertificate
