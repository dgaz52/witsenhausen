module
public import Witsenhausen.KnotIntegration
public import Witsenhausen.Interpolation
@[expose] public section

/-!
# Reduction to the knot minima

The continuous optimum is bounded below by a weighted sum of 81
nineteen-state minimization problems. These are real infima. Replacing
them by the reported numerical ordinates requires a separate inequality
at each knot.
-/

open MeasureTheory Real Set
namespace Witsenhausen.ChainCertificate

noncomputable def allowance : ℝ := (1/100+1/8)*(1/80)^2

noncomputable def chainObjective (z : ℝ) (s : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range 19, weight z i * (1/25 * (s i - source 0 i)^2 + allowance)) +
    ∫ y, fourDensity (Finset.range 19) (weight z) s 18 y

noncomputable def candidates (z : ℝ) : Set ℝ :=
  insert 0.772 {v | ∃ s, Monotone s ∧ max 0 (chainObjective z s) = v}

noncomputable def nodeFloor (j : ℕ) := sInf (candidates (knot j))

theorem candidates_bdd (z : ℝ) : BddBelow (candidates z) := by
  refine ⟨0,?_⟩
  rintro v (rfl | ⟨s,_,rfl⟩)
  · norm_num
  · exact le_max_left _ _

theorem nodeFloor_le (j : ℕ) : nodeFloor j ≤ 0.772 :=
  csInf_le (candidates_bdd _) (mem_insert _ _)

private lemma knotRiskInt {B H : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : c ∈ CodeCube) (t : ℝ) :
    Integrable (fun v => (t - g_c B H c (t + v)) ^ 2) stdGauss := by
  have hcont : Continuous (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) :=
    (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
  have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
    (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact risk_integrand_le_majorant hB (abs_nonneg t) H c le_rfl v


theorem nodeFloor_trial (j : ℕ) (x : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    nodeFloor j ≤ profile (trial 12 62 c x allowance) (knot j) := by
  let a := fun i => f_min (1/25) 12 62 c (source x i)
  let s := fun i => a i - x
  let g := fun y => g_c 12 62 c (y+x) - x
  have hk : (0:ℝ) < 1/25 := by norm_num
  have hB : (0:ℝ) ≤ 12 := by norm_num
  have hm : Monotone s := by
    intro i j hij
    apply sub_le_sub_right
    apply f_min_mono hk hB 62 hc
    unfold source
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have he (i : ℕ) : (fun v => (s i - g (s i+v))^2) =
      (fun v => (a i - g_c 12 62 c (a i+v))^2) := by
    funext v
    unfold s g
    rw [show a i - x + v + x = a i + v by ring,sub_sub_sub_cancel_right]
  have h := (integrated (Finset.range 19) (weight (knot j)) s 18 g
    ⟨0,by simp⟩ (fun _ _ => exp_pos _) hm
    (fun i _ => by rw [he]; exact knotRiskInt hB hc (a i))).2
  apply le_trans (csInf_le (candidates_bdd (knot j))
    (show max 0 (chainObjective (knot j) s) ∈ candidates (knot j) from
      Or.inr ⟨s,hm,rfl⟩))
  apply max_le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (exp_pos _).le
      (add_nonneg (m_c_nonneg hk.le _ _ _ _) (by unfold allowance; positivity))
  · unfold chainObjective
    apply (add_le_add le_rfl h).trans_eq
    rw [← Finset.sum_add_distrib]
    unfold profile
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold trial
    rw [← Q_c_f_min_eq_m_c hk hB 62 hc, he]
    have he' : s i - source 0 i = a i - source x i := by unfold s source; ring
    rw [he']
    unfold Q_c condLoss R_c
    unfold a
    ring

theorem sum_barriers (values : ℕ → ℝ) {F : ℝ → ℝ} (hi : Integrable F)
    (h : ∀ j < 80, ∀ x ∈ Icc (knot j) (knot (j+1)),
      barrier (knot j) (knot (j+1)) (values j) (values (j+1)) x ≤ F x) :
    let q := (203:ℝ)/6400
    q/2 * (∑ j ∈ Finset.range 80, (values j + values (j+1))) - 0.36 * (203/80) * q^2/12 ≤ ∫ x in window, F x := by
  intro q
  have hs (j : ℕ) : knot (j+1) - knot j = q := by unfold knot q; push_cast; ring
  have hi' (j : ℕ) (_hj : j < 80) : IntervalIntegrable F volume (knot j) (knot (j+1)) :=
    hi.intervalIntegrable
  have hsum : (∑ j ∈ Finset.range 80, (q/2*(values j+values (j+1)) - 0.36*q^3/12)) ≤
      ∫ x in knot 0..knot 80, F x := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals hi']
    refine Finset.sum_le_sum fun j hj => ?_
    have hlt : knot j < knot (j+1) := sub_pos.mp ((hs j).symm ▸ (by unfold q; norm_num : 0 < q))
    have he := barrier_area hlt (values j) (values (j+1))
    rw [hs] at he
    rw [← he]
    apply intervalIntegral.integral_mono_on hlt.le _ hi.intervalIntegrable (h j (Finset.mem_range.mp hj))
    exact Continuous.intervalIntegrable (by unfold barrier; fun_prop) _ _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold window
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num :
    -(203/160:ℝ) ≤ 203/160)]
  rw [show knot 0 = -(203/160:ℝ) by norm_num [knot],
      show knot 80 = (203/160:ℝ) by norm_num [knot]] at hsum
  refine le_trans (le_of_eq ?_) hsum
  unfold q
  push_cast
  ring


theorem weighted_lower (values : ℕ → ℝ) (hv : ∀ j ≤ 80, values j ≤ nodeFloor j) :
    let q := (203:ℝ)/6400
    (q/2 * (∑ j ∈ Finset.range 80, (values j + values (j+1))) -
      0.36*(203/80)*q^2/12) / (5*√(2*π)) - allowance ≤ controlMinCost (1/25) 5 := by
  intro q
  have he : 0 ≤ allowance := by unfold allowance; positivity
  obtain ⟨c,hc,hi,h⟩ := trial_integral he
  apply le_trans _ h
  apply sub_le_sub_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_barriers values hi
  intro j hj x hx
  have h₁ := hv j (by omega)
  have h₂ := hv (j+1) (by omega)
  have ha : -(203/160:ℝ) ≤ knot j := by unfold knot; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hb : knot (j+1) ≤ 203/160 := by
    have hh : (j:ℝ) < 80 := by exact_mod_cast hj
    unfold knot
    push_cast
    linarith [show (j:ℝ) + 1 ≤ 80 by exact_mod_cast hj]
  have hq : knot (j+1) - knot j = 203/6400 := by unfold knot; push_cast; ring
  exact profile_interpolate ha hb (by linarith) hq.le (h₁.trans (nodeFloor_le _))
    (h₂.trans (nodeFloor_le _)) (h₁.trans (nodeFloor_trial j x hc))
    (h₂.trans (nodeFloor_trial (j+1) x hc))
    (fun i _ => add_nonneg (m_c_nonneg (by norm_num) _ _ _ _) he)
    (trial_sum_le (by norm_num) _ hc x _) x hx

theorem continuous_knot_bound :
    let q := (203:ℝ)/6400
    (q/2 * (∑ j ∈ Finset.range 80, (nodeFloor j + nodeFloor (j+1))) -
      0.36*(203/80)*q^2/12) / (5*√(2*π)) - allowance ≤ controlMinCost (1/25) 5 :=
  weighted_lower nodeFloor (fun _ _ => le_rfl)

/-- The remaining numerical comparison is explicit in the hypothesis. -/
theorem lower_of_verified_nodes (h : ∀ j ≤ 80, ordinate j ≤ nodeFloor j) :
    0.1561947 < controlMinCost (1/25) 5 := by
  have hl := weighted_lower ordinate h
  dsimp only at hl
  rw [ordinate_sum,doubledSum_check] at hl
  apply lt_of_lt_of_le normalized_margin
  apply le_trans _ hl
  unfold allowance
  norm_num

end Witsenhausen.ChainCertificate
