module

public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section


open MeasureTheory ProbabilityTheory Real Filter Topology
namespace Witsenhausen

theorem optimal_posterior_representation {k σ B H : ℝ} (hk : 0 < k) (hs : 0 < σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H)
    {f g : ℝ → ℝ} (hadm : Admissible σ f g) (ho : witsCost k σ f g = JStar k σ) :
    M_val k σ B H (postCode σ f) = JStar k σ ∧
    Admissible σ f (g_c B H (postCode σ f)) ∧
    witsCost k σ f (g_c B H (postCode σ f)) = JStar k σ ∧
    ∀ᵐ u ∂stdGauss, f (σ * u) = f_min k B H (postCode σ f) (σ * u) := by
  have hσ := hs.le
  have hle := ho.le.trans (JStar_le_zero_cost hk.le)
  have hB0 : 0 ≤ B := by linarith
  have hc : postCode σ f ∈ CodeCube := postCode_mem_codeCube hadm.1
  obtain ⟨hsec_le, hadm_post⟩ := secondCharge_postCode_le hk hσ hB hH hadm hle
  -- Step 1: witsCost k σ f (g_c B H (postCode σ f)) ≤ witsCost k σ f g
  have hcost_le : witsCost k σ f (g_c B H (postCode σ f)) ≤ witsCost k σ f g := by
    rw [witsCost_eq_charges hadm_post, witsCost_eq_charges hadm]
    linarith
  -- Step 2: M_val k σ B H (postCode σ f) ≤ witsCost k σ f (g_c B H (postCode σ f))
  have hcost_int : Integrable (costIntegrand k σ f (g_c B H (postCode σ f))) stdGaussProd := by
    unfold costIntegrand
    exact ((hadm_post.2.2.1.comp_fst stdGauss).const_mul k).add hadm_post.2.2.2
  have hcost_eq : witsCost k σ f (g_c B H (postCode σ f)) =
      ∫ u : ℝ, Q_c k B H (postCode σ f) (σ * u) (f (σ * u)) ∂stdGauss := by
    unfold witsCost stdGaussProd
    rw [integral_prod _ hcost_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold costIntegrand
    have hv_int : Integrable (fun v : ℝ =>
        (f (σ * u) - g_c B H (postCode σ f) (f (σ * u) + v)) ^ 2) stdGauss := by
      set t : ℝ := f (σ * u)
      have hcont : Continuous (fun v : ℝ => (t - g_c B H (postCode σ f) (t + v)) ^ 2) :=
        (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
      have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
        (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
      refine hmaj.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB0 (abs_nonneg t) H (postCode σ f) le_rfl v
    dsimp only
    rw [integral_add (integrable_const _) hv_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  have hm_int : Integrable (fun u : ℝ => m_c k B H (postCode σ f) (σ * u)) stdGauss := by
    have hcont : Continuous (fun u : ℝ => m_c k B H (postCode σ f) (σ * u)) :=
      (continuous_m_c_in_x hk hB0 H hc).comp (continuous_const.mul continuous_id)
    have hmaj : Integrable (fun u : ℝ => k * σ ^ 2 * u ^ 2 + (8 + 2 * B ^ 2)) stdGauss :=
      (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (m_c_nonneg (le_of_lt hk) B H (postCode σ f) (σ * u))]
    have := m_c_le (le_of_lt hk) hB0 H hc (σ * u)
    have hsq : k * (σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
    linarith
  have hQ_int : Integrable (fun u : ℝ => Q_c k B H (postCode σ f) (σ * u) (f (σ * u))) stdGauss := by
    have h1 := hcost_int.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    unfold costIntegrand
    have hv_int : Integrable (fun v : ℝ =>
        (f (σ * u) - g_c B H (postCode σ f) (f (σ * u) + v)) ^ 2) stdGauss := by
      set t : ℝ := f (σ * u)
      have hcont : Continuous (fun v : ℝ => (t - g_c B H (postCode σ f) (t + v)) ^ 2) :=
        (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
      have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
        (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
      refine hmaj.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB0 (abs_nonneg t) H (postCode σ f) le_rfl v
    dsimp only
    rw [integral_add (integrable_const _) hv_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  have hM_le : M_val k σ B H (postCode σ f) ≤ witsCost k σ f (g_c B H (postCode σ f)) := by
    rw [hcost_eq]
    unfold M_val
    refine integral_mono hm_int hQ_int fun u => ?_
    unfold m_c
    exact csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H _ _ t⟩
      ⟨f (σ * u), rfl⟩
  have he := le_antisymm (hcost_le.trans ho.le) (JStar_le_witsCost hk.le hadm_post)
  have hm := le_antisymm (hM_le.trans he.le) (JStar_le_M_val hk hB0 H σ hc)
  refine ⟨hm, hadm_post, he, ?_⟩
  have low (x t : ℝ) : m_c k B H (postCode σ f) x ≤ Q_c k B H (postCode σ f) x t :=
    csInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact Q_c_nonneg hk.le B H _ _ z⟩ ⟨t,rfl⟩
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun u => sub_nonneg.mpr (low (σ*u) (f (σ*u)))) (hQ_int.sub hm_int)).mp (by
      rw [integral_sub hQ_int hm_int, ← hcost_eq, he]
      exact sub_eq_zero.mpr hm.symm)
  filter_upwards [hz, ae_unique_minimizer hk hB0 H hs.ne' hc] with u hu htie
  have hmin : IsMinOn (Q_c k B H (postCode σ f) (σ*u)) Set.univ (f (σ*u)) := by
    intro t _
    exact (sub_eq_zero.mp hu).le.trans (low _ t)
  let x := σ*u
  let cStar := postCode σ f
  let t₀ := f x
  have hSbdd_below : BddBelow { t : ℝ | IsMinOn (Q_c k B H cStar x) Set.univ t } := by
    refine ⟨-(2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k)), fun t ht => ?_⟩
    exact (abs_le.mp (minimizer_abs_le hk (by positivity) (R_c_nonneg B H cStar)
      (R_c_zero_le hB0 H hc) ht)).1
  have hSbdd_above : BddAbove { t : ℝ | IsMinOn (Q_c k B H cStar x) Set.univ t } := by
    refine ⟨2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k), fun t ht => ?_⟩
    exact (abs_le.mp (minimizer_abs_le hk (by positivity) (R_c_nonneg B H cStar)
      (R_c_zero_le hB0 H hc) ht)).2
  have hge : f_min k B H cStar x ≤ t₀ := csInf_le hSbdd_below hmin
  have hle : t₀ ≤ f_max k B H cStar x := le_csSup hSbdd_above hmin
  exact le_antisymm (hle.trans htie.ge) hge
end Witsenhausen
