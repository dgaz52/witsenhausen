module

public import Witsenhausen.RationalBudget
public import Witsenhausen.FiniteDistance

@[expose] public section

/-!
# Certified recovery of a first control

A rational stopping test combines the first-action diameter of the finite
list with its guaranteed coverage of every optimum. Success certifies the
selected row against all optima, even without assuming uniqueness.
Essential uniqueness guarantees eventual success for every positive tolerance.
-/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open FiniteRule

def firstBudget (k σ : ℚ) (p : ℕ) : ℚ :=
  2 * (firstDiameter k σ p p + 2 / 2^p) + 2 * budgetQ k σ p

def recoverFirst (k σ ε : ℚ) (p : ℕ) : Option Answer :=
  if 1 ≤ p ∧ firstBudget k σ p < ε then (policyList k σ p).head? else none

private theorem firstLp {σ : ℝ} {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) :
    MemLp (fun u => a (σ*u)) 2 stdGauss := by
  have hm := ha.1
  exact (memLp_two_iff_integrable_sq (show Measurable (fun u => a (σ*u)) by fun_prop).aestronglyMeasurable).mpr ha.2.2.1

private theorem first_triangle {a b c : ℝ → ℝ}
    (ha : MemLp a 2 stdGauss) (hb : MemLp b 2 stdGauss) (hc : MemLp c 2 stdGauss) :
    (∫ x, (a x - c x)^2 ∂stdGauss) ≤
      2 * (∫ x, (a x - b x)^2 ∂stdGauss) + 2 * (∫ x, (b x - c x)^2 ∂stdGauss) := by
  have h1 : Integrable (fun x => (a x - b x)^2) stdGauss := (ha.sub hb).integrable_sq
  have h2 : Integrable (fun x => (b x - c x)^2) stdGauss := (hb.sub hc).integrable_sq
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  exact integral_mono (ha.sub hc).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2))
    (fun x => by nlinarith [sq_nonneg (a x - 2*b x + c x)])

private theorem first_le_joint (σ : ℝ) (a b c d : ℝ → ℝ) :
    (∫ u, (a (σ*u) - c (σ*u))^2 ∂stdGauss) ≤ jointError σ a b c d :=
  le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem firstBudget_spec {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} (hp : 1 ≤ p) {A : Answer} (hA : A ∈ policyList k σ p)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    (∫ u, (A.first σ (σ*u) - a (σ*u))^2 ∂stdGauss) < firstBudget k σ p := by
  obtain ⟨s,_,h⟩ := certified_path hk hs ha ho
  obtain ⟨hB,he⟩ := h p hp
  let B := pathPolicy k σ p s
  have hf := (first_le_joint σ (B.first σ) B.second a b).trans
    (he.trans (budgetQ_spec hk hs p))
  have hd := (firstDiameter_spec hk hs p p).2 A hA B hB
  unfold firstMSE at hd
  have ht := first_triangle (firstLp (policyList_sound hk hs hp hA).2.1)
    (firstLp (policyList_sound hk hs hp hB).2.1) (firstLp ha)
  unfold firstBudget
  push_cast
  exact lt_of_le_of_lt ht (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd (by norm_num))
    (mul_le_mul_of_nonneg_left hf (by norm_num)))

theorem recoverFirst_sound {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} {A : Answer} (h : recoverFirst k σ ε p = some A)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    A ∈ policyList k σ p ∧ 1 ≤ p ∧
    (∫ u, (A.first σ (σ*u) - a (σ*u))^2 ∂stdGauss) < ε := by
  unfold recoverFirst at h
  split at h
  next ht =>
    have hm : A ∈ policyList k σ p := List.mem_of_mem_head? (by rw [h]; simp)
    exact ⟨hm,ht.1,(firstBudget_spec hk hs ht.1 hm ha ho).trans (Rat.cast_lt.mpr ht.2)⟩
  next => contradiction

theorem recoverFirst_eventually {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hu : UniqueControls k σ) (he : 0 < ε) :
    ∀ᶠ p in atTop, ∃ A, recoverFirst k σ ε p = some A := by
  have he' : (0:ℝ) < ε := Rat.cast_pos.mpr he
  have hr : (0:ℝ) < ε/8 := by positivity
  have hb : Tendsto (fun p => (budgetQ k σ p : ℝ)) atTop (𝓝 0) := by
    simpa using rapid_budgetQ hk hs 0
  have ht : Tendsto (fun p : ℕ => (2:ℝ)/2^p) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa only [one_div, inv_pow, div_eq_mul_inv,mul_zero,one_mul] using h
  filter_upwards [eventually_ge_atTop 1,hb.eventually (gt_mem_nhds hr),
    ht.eventually (gt_mem_nhds hr),(unique_iff_list_diameter hk hs).mp hu _ hr] with p hp hb' ht' hd
  have hD := (firstDiameter_spec hk hs p p).1 _ hr.le (fun A hA B hB =>
    (first_le_joint σ (A.first σ) A.second (B.first σ) B.second).trans (hd A hA B hB).le)
  have h : firstBudget k σ p < ε := by
    apply (Rat.cast_lt (K := ℝ)).mp
    unfold firstBudget
    push_cast
    linarith
  rw [recoverFirst,ite_eq_left ⟨hp,h⟩]
  obtain ⟨A,hA⟩ := policyList_nonempty hk hs p
  cases hL : policyList k σ p with
  | nil => simp [hL] at hA
  | cons a _ => exact ⟨a,rfl⟩

end Witsenhausen.Numeric
