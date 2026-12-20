module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Witsenhausen.ProfileEnergy
open Finset
variable {ι : Type*} [Fintype ι]

/-- Weighted row estimates control the Gram form. -/
theorem row_bound (G : ι → ι → ℝ) (w x l : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hg : ∀ i j, 0 ≤ G i j)
    (sym : ∀ i j, G i j = G j i)
    (rows : ∀ i, ∑ j, G i j * w j ≤ (1 - l i) * w i) :
    ∑ i, ∑ j, G i j * x i * x j ≤ ∑ i, (1 - l i) * x i ^ 2 := by
  let f (i j : ι) := G i j * w j * (x i ^ 2 / w i)
  have pair (i j : ι) : 2 * (G i j * x i * x j) ≤ f i j + f j i := by
    dsimp [f]
    rw [sym j i]
    have hi := hw i
    have hj := hw j
    field_simp
    nlinarith only [mul_nonneg (hg i j) (sq_nonneg (w j * x i - w i * x j))]
  have each (i : ι) : ∑ j, f i j ≤ (1 - l i) * x i ^ 2 := by
    dsimp [f]
    rw [← sum_mul]
    have hi := hw i
    apply (mul_le_mul_of_nonneg_right (rows i) (show 0 ≤ x i ^ 2 / w i by positivity)).trans
    exact le_of_eq (by field_simp)
  have h : ∑ i, ∑ j, 2 * (G i j * x i * x j) ≤ ∑ i, ∑ j, (f i j + f j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum] at h
  have swap : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := sum_comm
  rw [swap] at h
  have b : ∑ i, ∑ j, f i j ≤ ∑ i, (1 - l i) * x i ^ 2 :=
    sum_le_sum fun i _ => each i
  linarith

theorem extract (x r l : ι → ℝ) (hl : ∀ i, 0 < l i)
    {E gain : ℝ} (hcost : (∑ i, (x i ^ 2 - 2 * r i * x i)) - gain ≤ E / 2)
    (hgain : gain ≤ ∑ i, (1 - l i) * x i ^ 2)
    (res : (∑ i, (r i)^2 / l i) ≤ 9e-53) (k : ι)
    (margin : 0.00874 ≤ l k) (hr : r k ≤ 1e-27) :
    -1.8e-52 ≤ E ∧
      x k ≤ 1e-27 / 0.00874 + Real.sqrt ((E / 2 + 9e-53) / 0.00874) := by
  have he : (∑ i, l i * (x i - r i / l i)^2) =
      (∑ i, (x i ^ 2 - 2 * r i * x i)) - (∑ i, (1 - l i) * x i ^ 2) +
      ∑ i, (r i)^2 / l i := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := hl i
    field_simp
    ring
  have term : l k * (x k - r k / l k)^2 ≤ ∑ i, l i * (x i - r i / l i)^2 :=
    single_le_sum (fun i _ => mul_nonneg (hl i).le (sq_nonneg (x i - r i / l i))) (mem_univ k)
  have sm : 0.00874 * (x k - r k / l k)^2 ≤ E / 2 + 9e-53 := by
    apply (mul_le_mul_of_nonneg_right margin (sq_nonneg _)).trans
    linarith
  have root : |x k - r k / l k| ≤ Real.sqrt ((E / 2 + 9e-53) / 0.00874) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.00874)]
    linarith
  have ratio : r k / l k ≤ 1e-27 / 0.00874 := by
    rw [div_le_div_iff₀ (hl k) (by norm_num : (0:ℝ) < 0.00874)]
    linarith
  constructor
  · nlinarith [sq_nonneg (x k - r k / l k)]
  · linarith [(abs_le.mp root).2]

end Witsenhausen.ProfileEnergy
