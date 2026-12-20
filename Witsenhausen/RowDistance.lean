module
public import Witsenhausen.RowSearch
@[expose] public section
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

theorem state_lp {l τ : ℚ} (hl : 0 < l) (ht : 0 < τ) (p : ℕ) (s : ℕ → Bool) :
    Measurable (state (pathPolicy l τ p s)) ∧ MemLp (state (pathPolicy l τ p s)) 2 stdGauss := by
  let _ : FiniteRule.Family := chosenFamily l τ hl ht
  have ht' := (Rat.cast_pos (K := ℝ)).mpr ht
  have he : state (pathPolicy l τ p s) = fun u =>
      FiniteRule.rowPolicy l τ p (FiniteRule.stringToRect l τ p s) (τ*u) := by
    funext u
    rw [← normalized _ ht',path_eq _ _ hl ht,FiniteRule.pathFirst_eq]
    unfold FiniteRule.pathFirst
    ring
  rw [he]
  have hm : Measurable (fun u : ℝ => FiniteRule.rowPolicy l τ p (FiniteRule.stringToRect l τ p s) (τ*u)) := (FiniteRule.measurable_rowPolicy l τ p (FiniteRule.stringToRect l τ p s)).comp
    (measurable_const.mul measurable_id)
  refine ⟨hm,(memLp_const (FiniteRule.stageT l τ p : ℝ)).mono' hm.aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact FiniteRule.row_abs_grid _ _ _ _ _

theorem minimizer_lp {k σ B H : ℝ} (hk : 0 < k) (hB : 0 ≤ B) {c : ℕ → ℝ}
    (hc : c ∈ CodeCube) : MemLp (fun u => f_min k B H c (σ*u)) 2 stdGauss := by
  have ha := admissible_f_min_g_c hk hB H σ hc
  have hu := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr integrable_sq_stdGauss
  have hm := ha.1
  have hv := (memLp_two_iff_integrable_sq
    (show Measurable (fun u => f_min k B H c (σ*u) - σ*u) by fun_prop).aestronglyMeasurable).mpr
    ha.2.2.1
  convert hv.add (hu.const_mul σ) using 1
  ext u
  simp

def gridError (l τ : ℚ) (p : ℕ) := 10*budgetQ l τ p + 4/(2:ℚ)^p

theorem grid_limit {l τ : ℚ} (hl : 0 < l) (ht : 0 < τ) :
    Tendsto (fun p => (gridError l τ p:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun p => (budgetQ l τ p : ℝ)) atTop (𝓝 0) := by
    simpa using rapid_budgetQ hl ht 0
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  simpa [gridError,div_eq_mul_inv] using (h.const_mul 10).add (h2.const_mul 4)

theorem query_sound {l τ : ℚ} (hl : 0 < l) (ht : 0 < τ) {f g : ℚ → ℚ} {p n : ℕ}
    {A : Answer} (ho : query f g l τ p n = some A) {s : ℕ → Bool}
    (hs : ∀ i, accepts f g i s = true) :
    Measurable (state A) ∧ MemLp (state A) 2 stdGauss ∧
      dev (state A) (exactState l τ s) < gridError l τ p := by
  unfold query at ho
  dsimp only at ho
  split at ho
  next h =>
    obtain ⟨t,ht',rfl⟩ := Option.map_eq_some_iff.mp ho
    have hm := List.mem_of_mem_head? (show t ∈ (rows f g l τ p n).head? from ht')
    obtain ⟨u,hu,he⟩ := represents hs l τ p n
    have hq := h t hm u hu
    rw [he] at hq
    have hr := state_lp hl ht p t
    refine ⟨hr.1,hr.2,?_⟩
    have hd := (distance hl ht p t s p).2.2
    have hc := row_dev hl ht p s
    have sq_sub_comm (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
    have h1 := triangle (a := state (pathPolicy l τ p t)) (b := state (pathPolicy l τ p s))
      (c := exactState l τ s) (hr.2.sub (state_lp hl ht p s).2).integrable_sq
      (by simpa only [sq_sub_comm] using hc.1)
    have h2 : dev (exactState l τ s) (state (pathPolicy l τ p s)) ≤ budgetQ l τ p := by
      simpa only [dev,sq_sub_comm] using hc.2
    have hq' := (Rat.cast_le (K := ℝ)).mpr hq
    unfold gridError
    push_cast at hq' ⊢
    rw [div_eq_mul_inv] at hd
    rw [div_eq_mul_inv]
    linarith only [hd,h1,h2,hq']
  next => contradiction

end Witsenhausen.Numeric.Named
