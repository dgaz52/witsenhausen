module

public import Witsenhausen.Schedule

@[expose] public section


open MeasureTheory ProbabilityTheory Real Filter Topology
namespace Witsenhausen.FiniteRule
-- Local instances allow independent schedules for each proof.
set_option linter.concreteInstances false
variable [Family]

noncomputable def stageR (k σ : ℝ) (p : ℕ) : ℕ :=
  (Family.pick k σ p).R

noncomputable def stageT (k σ : ℝ) (p : ℕ) : ℕ :=
  (Family.pick k σ p).T

noncomputable def stageS (k σ : ℝ) (p : ℕ) : ℕ :=
  stageT k σ p + stageR k σ p

noncomputable def stageW (k σ : ℝ) (p : ℕ) : ℕ :=
  3 * stageT k σ p + 2 * stageR k σ p + BParam σ + 1

lemma stageR_ge_two (k σ : ℝ) (p : ℕ) : 2 ≤ stageR k σ p :=
  (Family.pick k σ p).hR

lemma stageT_gt {k σ : ℝ} (_hk : 0 < k) (_hσ : 0 < σ) (p : ℕ) :
    2 * σ * (stageR k σ p : ℝ) + Real.sqrt (DParam σ / k) + 1 < (stageT k σ p : ℝ) :=
  (Family.pick k σ p).hcut _hk _hσ

lemma stageS_ge_one (k σ : ℝ) (p : ℕ) : 1 ≤ stageS k σ p := by
  have hR := stageR_ge_two k σ p
  unfold stageS
  omega

lemma stageW_pos (k σ : ℝ) (p : ℕ) : 0 < stageW k σ p := by
  unfold stageW
  omega

lemma stageR_T_tail_lt_eta {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) :
    (3 * k * σ ^ 2 + 2 * DParam σ + 54 * (stageT k σ p : ℝ) ^ 2 +
      6 * (BParam σ : ℝ) ^ 2 + 36) * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) < stageEta p :=
  (Family.pick k σ p).tail hk hσ

noncomputable def stageM (k σ : ℝ) (p : ℕ) : ℕ :=
  (Family.pick k σ p).a.m

noncomputable def stageL (k σ : ℝ) (p : ℕ) : ℕ :=
  (Family.pick k σ p).a.l

noncomputable def stageK (k σ : ℝ) (p : ℕ) : ℝ :=
  K_bound (stageS k σ p : ℝ) (stageM k σ p)

noncomputable def stageB0 (k σ : ℝ) (p : ℕ) : ℝ :=
  denomFloor (HParam σ : ℝ) (stageS k σ p : ℝ)

noncomputable def stageC (k σ : ℝ) (p : ℕ) : ℝ :=
  (stageB0 k σ p)⁻¹ + stageK k σ p * (stageB0 k σ p)⁻¹ ^ 2

lemma stageM_ge (k σ : ℝ) (p : ℕ) :
    64 * ((stageS k σ p : ℝ) + 1) ^ 2 ≤ (stageM k σ p : ℝ) :=
  (Family.pick k σ p).hm

lemma stageL_ge_one (k σ : ℝ) (p : ℕ) : 1 ≤ stageL k σ p :=
  (Family.pick k σ p).hl

lemma stageB0_pos (k σ : ℝ) (p : ℕ) : 0 < stageB0 k σ p :=
  Real.exp_pos _

lemma stageK_ge_one (k σ : ℝ) (p : ℕ) : 1 ≤ stageK k σ p :=
  one_le_K_bound (Nat.cast_nonneg _) _

lemma stageM_L_err_lt_eta (k σ : ℝ) (p : ℕ) :
    2 * (stageW k σ p : ℝ) * stageC k σ p *
      (2 * ((stageM k σ p : ℝ) + 2) * (1 / 2 : ℝ) ^ stageM k σ p +
        stageK k σ p * (2 : ℝ) ^ (1 - (stageL k σ p : ℤ))) < stageEta p :=
  (Family.pick k σ p).err

theorem M_val_sub_M_trunc_lt_eta {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let T := (stageT k σ p : ℝ)
    0 ≤ M_val k σ B H c - M_trunc k σ B H R T c ∧
    M_val k σ B H c - M_trunc k σ B H R T c < stageEta p := by
  intro B H R T
  have hB : 0 ≤ B := BParam_nonneg σ
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hT : 0 ≤ T := Nat.cast_nonneg _
  set δ_R : ℝ := (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4)
  have hδ_R_nn : 0 ≤ δ_R := by positivity

  have hpt : ∀ u ∈ Set.Icc (-R) R,
      m_trunc k B H R T c (σ * u) ≤ m_c k B H c (σ * u) ∧
      m_c k B H c (σ * u) ≤ m_trunc k B H R T c (σ * u) + δ_R := by
    intro u hu
    have hu_abs : |u| ≤ R := abs_le.mpr hu
    have hx_le : 2 * |σ * u| + Real.sqrt ((8 + 2 * B ^ 2) / k) ≤ T := by
      have hTgt := stageT_gt hk hσ p
      have hsu : |σ * u| ≤ σ * R := by
        rw [abs_mul, abs_of_pos hσ]
        exact mul_le_mul_of_nonneg_left hu_abs (le_of_lt hσ)
      have hD : 8 + 2 * B ^ 2 = DParam σ := rfl
      rw [hD]
      linarith
    rw [m_c_eq_sInf_Icc hk hB H hc (σ * u) T hx_le]
    unfold m_trunc
    have hKne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
    have hQt_bdd : BddBelow ((Q_trunc k B H R c (σ * u)) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) B H R c (σ * u) t⟩
    have hQc_bdd : BddBelow ((Q_c k B H c (σ * u)) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H c (σ * u) t⟩
    constructor
    · refine sInf_image_le_sInf_image hKne hQt_bdd (fun t ht => ?_)
      have hRdiff := (R_c_sub_R_trunc_le hB hR hT H hc (abs_le.mpr ht)).1
      unfold Q_trunc Q_c condLoss
      linarith
    · refine sInf_image_le_sInf_image_add hKne hQc_bdd (fun t ht => ?_)
      have hRdiff := (R_c_sub_R_trunc_le hB hR hT H hc (abs_le.mpr ht)).2
      unfold Q_trunc Q_c condLoss
      linarith

  have hint_mc := integrable_m_c_stdGauss hk hB σ H hc
  have hsplit : M_val k σ B H c =
      (∫ u in Set.Icc (-R) R, m_c k B H c (σ * u) ∂stdGauss) +
        (∫ u in {u : ℝ | R < |u|}, m_c k B H c (σ * u) ∂stdGauss) := by
    unfold M_val
    rw [← compl_Icc_neg_eq R]
    exact (integral_add_compl measurableSet_Icc hint_mc).symm
  have hint_mt : IntegrableOn (fun u : ℝ => m_trunc k B H R T c (σ * u)) (Set.Icc (-R) R) stdGauss := by
    have hcont : Continuous (fun u : ℝ => m_trunc k B H R T c (σ * u)) :=
      (continuous_m_trunc_in_x hB hT k H R hc).comp (continuous_const.mul continuous_id)
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hinner_ge : M_trunc k σ B H R T c ≤ ∫ u in Set.Icc (-R) R, m_c k B H c (σ * u) ∂stdGauss :=
    setIntegral_mono_on hint_mt hint_mc.integrableOn measurableSet_Icc (fun u hu => (hpt u hu).1)
  have hinner_le :
      (∫ u in Set.Icc (-R) R, m_c k B H c (σ * u) ∂stdGauss) - M_trunc k σ B H R T c ≤ δ_R := by
    unfold M_trunc
    rw [← integral_sub hint_mc.integrableOn hint_mt]
    have h1 : ∫ u in Set.Icc (-R) R, (m_c k B H c (σ * u) - m_trunc k B H R T c (σ * u)) ∂stdGauss ≤
        ∫ _ in Set.Icc (-R) R, δ_R ∂stdGauss :=
      setIntegral_mono_on (hint_mc.integrableOn.sub hint_mt)
        (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc
        (fun u hu => by linarith [(hpt u hu).2])
    have h2 : ∫ _ in Set.Icc (-R) R, δ_R ∂stdGauss ≤ δ_R := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
        have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at hle
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      nlinarith
    linarith
  set S_tail : Set ℝ := {u : ℝ | R < |u|}
  have hS_meas : MeasurableSet S_tail := measurableSet_lt measurable_const continuous_abs.measurable
  have htail_nn : 0 ≤ ∫ u in S_tail, m_c k B H c (σ * u) ∂stdGauss :=
    setIntegral_nonneg hS_meas (fun u _ => m_c_nonneg (le_of_lt hk) B H c (σ * u))
  have htail_le :
      ∫ u in S_tail, m_c k B H c (σ * u) ∂stdGauss ≤
        (3 * k * σ ^ 2 + 2 * DParam σ) * Real.exp (-R ^ 2 / 4) := by
    have hmaj : IntegrableOn (fun u : ℝ => k * σ ^ 2 * u ^ 2 + DParam σ) S_tail stdGauss :=
      ((integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)).integrableOn
    have h1 : ∫ u in S_tail, m_c k B H c (σ * u) ∂stdGauss ≤
        ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss := by
      refine setIntegral_mono_on hint_mc.integrableOn hmaj hS_meas (fun u _ => ?_)
      have hle := m_c_le (le_of_lt hk) hB H hc (σ * u)
      have hsq : k * (σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
      have hD : 8 + 2 * B ^ 2 = DParam σ := rfl
      linarith
    have h2 : ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss =
        k * σ ^ 2 * (∫ u in S_tail, u ^ 2 ∂stdGauss) + DParam σ * (stdGauss S_tail).toReal := by
      rw [integral_add (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
      ring
    have hprob := stdGauss_tail_prob_le hR
    have hsq := stdGauss_tail_sq_integral_le hR
    have hD_nn : 0 ≤ DParam σ := le_of_lt (DParam_pos σ)
    have hkσ_nn : 0 ≤ k * σ ^ 2 := by positivity
    nlinarith
  constructor
  · linarith
  · have htot := stageR_T_tail_lt_eta hk hσ p
    dsimp only [δ_R] at hinner_le
    linarith

theorem witsCost_sub_trunc_lt_eta {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_in : ∀ u : ℝ, |u| ≤ (stageR k σ p : ℝ) → |f (σ * u)| ≤ (stageT k σ p : ℝ))
    (hf_out : ∀ u : ℝ, (stageR k σ p : ℝ) < |u| → f (σ * u) = 0) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    Admissible σ f (g_c B H c) ∧
    0 ≤ witsCost k σ f (g_c B H c) -
      ∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss ∧
    witsCost k σ f (g_c B H c) -
      ∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss < stageEta p := by
  intro B H R
  set T : ℝ := (stageT k σ p : ℝ)
  have hB : 0 ≤ B := BParam_nonneg σ
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hf_all : ∀ u : ℝ, |f (σ * u)| ≤ T := by
    intro u
    by_cases hu : |u| ≤ R
    · exact hf_in u hu
    · rw [hf_out u (lt_of_not_ge hu), abs_zero]
      exact hT
  have hg_meas : Measurable (g_c B H c) := (continuous_g_c_in_y B H hc).measurable
  have hadm : Admissible σ f (g_c B H c) := by
    refine ⟨hf_meas, hg_meas, ?_, ?_⟩
    · have hmaj : Integrable (fun u : ℝ => 2 * T ^ 2 + 2 * σ ^ 2 * u ^ 2) stdGauss :=
        (integrable_const _).add (integrable_sq_stdGauss.const_mul _)
      refine hmaj.mono'
        (((hf_meas.comp (measurable_const.mul measurable_id)).sub
          (measurable_const.mul measurable_id)).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have habs : |f (σ * u)| ^ 2 = (f (σ * u)) ^ 2 := sq_abs _
      have hsq : (f (σ * u)) ^ 2 ≤ T ^ 2 := by
        rw [← habs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_all u) 2
      nlinarith [sq_nonneg (f (σ * u) + σ * u)]
    · have hf1 : Measurable (fun q : ℝ × ℝ => f (σ * q.1)) :=
        hf_meas.comp (measurable_const.mul measurable_fst)
      have hmeas_prod : Measurable (fun q : ℝ × ℝ =>
          (f (σ * q.1) - g_c B H c (f (σ * q.1) + q.2)) ^ 2) :=
        (hf1.sub (hg_meas.comp (hf1.add measurable_snd))).pow_const 2
      have hmaj : Integrable (fun q : ℝ × ℝ => 2 * (3 * T + B) ^ 2 + 8 * q.2 ^ 2) stdGaussProd :=
        (integrable_const _).add ((integrable_sq_stdGauss.comp_snd stdGauss).const_mul 8)
      refine hmaj.mono' hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB hT H c (hf_all q.1) q.2
  have hcost_int : Integrable (costIntegrand k σ f (g_c B H c)) stdGaussProd := by
    unfold costIntegrand
    exact ((hadm.2.2.1.comp_fst stdGauss).const_mul k).add hadm.2.2.2
  have hwits_eq : witsCost k σ f (g_c B H c) =
      ∫ u : ℝ, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss := by
    unfold witsCost stdGaussProd
    rw [integral_prod _ hcost_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold costIntegrand Q_c condLoss R_c
    have hv_int := integrable_risk_integrand hB H hc (f (σ * u))
    dsimp only
    rw [integral_add (integrable_const _) hv_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hQ_int : Integrable (fun u : ℝ => Q_c k B H c (σ * u) (f (σ * u))) stdGauss := by
    have h1 := hadm.2.2.1.const_mul k
    have h2 : Integrable (fun u : ℝ => R_c B H c (f (σ * u))) stdGauss := by
      have hm : Measurable (fun u : ℝ => R_c B H c (f (σ * u))) :=
        (continuous_R_c_in_t hB H hc).measurable.comp (hf_meas.comp (measurable_const.mul measurable_id))
      have hmaj : Integrable (fun _ : ℝ => 2 * (3 * T + B) ^ 2 + 8) stdGauss := integrable_const _
      refine hmaj.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (R_c_nonneg B H c _)]
      unfold R_c
      calc ∫ v : ℝ, (f (σ * u) - g_c B H c (f (σ * u) + v)) ^ 2 ∂stdGauss
          ≤ ∫ v : ℝ, (2 * (3 * T + B) ^ 2 + 8 * v ^ 2) ∂stdGauss :=
            integral_mono (integrable_risk_integrand hB H hc _)
              ((integrable_const _).add (integrable_sq_stdGauss.const_mul 8))
              (fun v => risk_integrand_le_majorant hB hT H c (hf_all u) v)
        _ = 2 * (3 * T + B) ^ 2 + 8 := by
            rw [integral_add (integrable_const _) (integrable_sq_stdGauss.const_mul 8),
                integral_const, integral_const_mul, integral_sq_stdGauss]
            simp [Measure.real, measure_univ]
    exact h1.add h2
  have hQt_int : IntegrableOn (fun u : ℝ => Q_trunc k B H R c (σ * u) (f (σ * u)))
      (Set.Icc (-R) R) stdGauss := by
    have hm : Measurable (fun u : ℝ => Q_trunc k B H R c (σ * u) (f (σ * u))) := by
      have hf1 : Measurable (fun u : ℝ => f (σ * u)) := hf_meas.comp (measurable_const.mul measurable_id)
      exact (measurable_const.mul ((hf1.sub (measurable_const.mul measurable_id)).pow_const 2)).add
        ((continuous_R_trunc_in_t hB H R hc).measurable.comp hf1)
    refine hQ_int.integrableOn.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Q_trunc_nonneg (le_of_lt hk) B H R c _ _)]
    have hle := (R_c_sub_R_trunc_le hB hR hT H hc (hf_all u)).1
    unfold Q_trunc Q_c condLoss
    linarith
  have hsplit : witsCost k σ f (g_c B H c) -
      ∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss =
      (∫ u in Set.Icc (-R) R, (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss) +
      (∫ u in {u : ℝ | R < |u|}, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss) := by
    rw [hwits_eq, ← integral_add_compl measurableSet_Icc hQ_int, compl_Icc_neg_eq R]
    have hsub :
        (∫ u in Set.Icc (-R) R, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss) -
        (∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss) =
        ∫ u in Set.Icc (-R) R, (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss := by
      rw [← integral_sub hQ_int.integrableOn hQt_int]
      refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
      unfold Q_c condLoss Q_trunc
      ring
    linarith
  set S_tail : Set ℝ := {u : ℝ | R < |u|}
  have hS_meas : MeasurableSet S_tail := measurableSet_lt measurable_const continuous_abs.measurable
  have hpart1_nn : 0 ≤ ∫ u in Set.Icc (-R) R,
      (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => (R_c_sub_R_trunc_le hB hR hT H hc (hf_all u)).1)
  have hpart2_nn : 0 ≤ ∫ u in S_tail, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss :=
    setIntegral_nonneg hS_meas (fun u _ => Q_c_nonneg (le_of_lt hk) B H c _ _)
  have hpart1_le :
      ∫ u in Set.Icc (-R) R, (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss ≤
        (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by
    have hdiff_int : IntegrableOn
        (fun u : ℝ => R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u)))
        (Set.Icc (-R) R) stdGauss := by
      have heq : (fun u : ℝ => R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) =
          fun u => Q_c k B H c (σ * u) (f (σ * u)) - Q_trunc k B H R c (σ * u) (f (σ * u)) := by
        ext u; unfold Q_c condLoss Q_trunc; ring
      rw [heq]
      exact hQ_int.integrableOn.sub hQt_int
    have h1 := setIntegral_mono_on hdiff_int (integrableOn_const (hs := measure_ne_top _ _))
      measurableSet_Icc (fun u _ => (R_c_sub_R_trunc_le hB hR hT H hc (hf_all u)).2)
    have h2 : ∫ _ in Set.Icc (-R) R, ((54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4)) ∂stdGauss ≤
        (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
        have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at hle
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      have hnn : 0 ≤ (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by positivity
      nlinarith
    linarith
  have hpart2_le :
      ∫ u in S_tail, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss ≤
        (3 * k * σ ^ 2 + 2 * DParam σ) * Real.exp (-R ^ 2 / 4) := by
    have hmaj : IntegrableOn (fun u : ℝ => k * σ ^ 2 * u ^ 2 + DParam σ) S_tail stdGauss :=
      ((integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)).integrableOn
    have h1 : ∫ u in S_tail, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss ≤
        ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss := by
      refine setIntegral_mono_on hQ_int.integrableOn hmaj hS_meas (fun u hu => ?_)
      rw [hf_out u hu]
      unfold Q_c condLoss
      have hR0 : R_c B H c 0 ≤ DParam σ := R_c_zero_le hB H hc
      have hsq : k * (0 - σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
      linarith
    have h2 : ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss =
        k * σ ^ 2 * (∫ u in S_tail, u ^ 2 ∂stdGauss) + DParam σ * (stdGauss S_tail).toReal := by
      rw [integral_add (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
      ring
    have hprob := stdGauss_tail_prob_le hR
    have hsq := stdGauss_tail_sq_integral_le hR
    have hD_nn : 0 ≤ DParam σ := le_of_lt (DParam_pos σ)
    have hkσ_nn : 0 ≤ k * σ ^ 2 := by positivity
    nlinarith
  refine ⟨hadm, ?_, ?_⟩
  · linarith
  · have htot := stageR_T_tail_lt_eta hk hσ p
    linarith

lemma abs_g_c_sub_le_stage_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {y : ℝ} (hy : |y| ≤ (stageS k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |g_c B H c y - g_c B H (repCode m l r) y| ≤
      stageC k σ p * (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m +
        stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ))) := by
  intro B H m l
  set S : ℝ := (stageS k σ p : ℝ)
  set K : ℝ := stageK k σ p
  set b0 : ℝ := stageB0 k σ p
  set δ : ℝ := 2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + K * (2 : ℝ) ^ (1 - (l : ℤ))
  have hS1 : (1 : ℝ) ≤ S := by dsimp only [S]; exact_mod_cast stageS_ge_one k σ p
  have hS0 : 0 ≤ S := by linarith
  have hm := stageM_ge k σ p
  have hA := abs_A_c_sub_le_of_inRect hS1 hm hc hr hy
  have hA' := abs_A_c_deriv_sub_le_of_inRect hS1 hm hc hr hy
  have hK_bound : |A_c_deriv c y| ≤ K := abs_A_c_deriv_le_K_bound hS1 hm hc hy
  have hby_pos : 0 < denomFloor H y := Real.exp_pos _
  have hb0_pos : 0 < b0 := stageB0_pos k σ p
  have hb0_le : b0 ≤ denomFloor H y := denomFloor_ge_of_abs_le (HParam_nonneg σ) hS0 hy
  have hK_nn : 0 ≤ K := by linarith [stageK_ge_one k σ p]
  have hL_nn : 0 ≤ linearEnvelope B y := by
    unfold linearEnvelope
    linarith [abs_nonneg y, BParam_nonneg σ]
  have hdiv := clipped_div_diff_le hby_pos hK_nn hL_nn hA hA' hK_bound
  have hinv_le : (denomFloor H y)⁻¹ ≤ b0⁻¹ :=
    inv_anti₀ hb0_pos hb0_le
  have hC_le : (denomFloor H y)⁻¹ + K * (denomFloor H y)⁻¹ ^ 2 ≤ stageC k σ p := by
    unfold stageC
    have hsq_le : (denomFloor H y)⁻¹ ^ 2 ≤ b0⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_le 2
    nlinarith
  have hδ_nn : 0 ≤ δ := by positivity
  unfold g_c clippedDecoder
  exact le_trans hdiv (mul_le_mul_of_nonneg_right hC_le hδ_nn)

theorem abs_g_c_sub_lt_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {y : ℝ} (hy : |y| ≤ (stageS k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let W := (stageW k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |g_c B H c y - g_c B H (repCode m l r) y| < stageEta p / (2 * W) := by
  intro B H W m l
  have hW_pos : 0 < W := Nat.cast_pos.mpr (stageW_pos k σ p)
  have hle := abs_g_c_sub_le_stage_of_inRect k σ p hc hr hy
  have hlt := stageM_L_err_lt_eta k σ p
  have hdiv : stageC k σ p *
      (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ))) <
      stageEta p / (2 * W) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * W)]
    linarith
  exact lt_of_le_of_lt hle hdiv

lemma abs_R_trunc_sub_le_stage_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {t : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let W := (stageW k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |R_trunc B H R c t - R_trunc B H R (repCode m l r) t| ≤
      2 * W * stageC k σ p *
        (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ))) := by
  intro B H R W m l
  set c' : ℕ → ℝ := repCode m l r
  have hc' : c' ∈ CodeCube := repCode_mem_codeCube m l r
  have hB : 0 ≤ B := BParam_nonneg σ
  set T : ℝ := (stageT k σ p : ℝ)
  set S : ℝ := (stageS k σ p : ℝ)
  set ε : ℝ := 2 * W * stageC k σ p *
    (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ)))
  have hε_nn : 0 ≤ ε := by
    have hK_nn : 0 ≤ stageK k σ p := by linarith [stageK_ge_one k σ p]
    have hC_nn : 0 ≤ stageC k σ p := by
      unfold stageC
      have := stageB0_pos k σ p
      positivity
    positivity
  unfold R_trunc
  rw [← integral_sub (integrable_risk_integrand hB H hc t).integrableOn
        (integrable_risk_integrand hB H hc' t).integrableOn]
  have hpt : ∀ v ∈ Set.Icc (-R) R,
      ‖(t - g_c B H c (t + v)) ^ 2 - (t - g_c B H c' (t + v)) ^ 2‖ ≤ ε := by
    intro v hv
    rw [Real.norm_eq_abs]
    have hv_abs : |v| ≤ R := abs_le.mpr hv
    have hyv : |t + v| ≤ S := by
      have hS_eq : S = T + R := by dsimp only [S, T, R, stageS]; push_cast; ring
      have htri := abs_add_le t v
      linarith
    have hW_ge : 3 * T + 2 * R + B ≤ W := by
      have hW_eq : W = 3 * T + 2 * R + B + 1 := by
        dsimp only [W, T, R, B, stageW]; push_cast; ring
      linarith
    have hres1 : |t - g_c B H c (t + v)| ≤ W := by
      have hg1 : |g_c B H c (t + v)| ≤ 2 * |t + v| + B := abs_clippedDecoder_le hB H _ _ _
      have htri1 := abs_sub t (g_c B H c (t + v))
      have htri2 := abs_add_le t v
      linarith
    have hres2 : |t - g_c B H c' (t + v)| ≤ W := by
      have hg2 : |g_c B H c' (t + v)| ≤ 2 * |t + v| + B := abs_clippedDecoder_le hB H _ _ _
      have htri1 := abs_sub t (g_c B H c' (t + v))
      have htri2 := abs_add_le t v
      linarith
    have hsum_le : |(t - g_c B H c (t + v)) + (t - g_c B H c' (t + v))| ≤ 2 * W := by
      have htri := abs_add_le (t - g_c B H c (t + v)) (t - g_c B H c' (t + v))
      linarith
    have hfact :
        (t - g_c B H c (t + v)) ^ 2 - (t - g_c B H c' (t + v)) ^ 2 =
          ((t - g_c B H c (t + v)) + (t - g_c B H c' (t + v))) *
            (g_c B H c' (t + v) - g_c B H c (t + v)) := by ring
    rw [hfact, abs_mul, abs_sub_comm]
    have hgdiff := abs_g_c_sub_le_stage_of_inRect k σ p hc hr hyv
    calc |(t - g_c B H c (t + v)) + (t - g_c B H c' (t + v))| *
            |g_c B H c (t + v) - g_c B H c' (t + v)|
        ≤ (2 * W) * (stageC k σ p *
            (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m +
              stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ)))) :=
          mul_le_mul hsum_le hgdiff (abs_nonneg _) (by positivity)
      _ = ε := by dsimp only [ε]; ring
  have hnorm := norm_setIntegral_le_of_norm_le_const (measure_lt_top stdGauss _) hpt
  rw [Real.norm_eq_abs, Measure.real] at hnorm
  have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
    have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  nlinarith

theorem abs_R_trunc_sub_lt_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {t : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |R_trunc B H R c t - R_trunc B H R (repCode m l r) t| < stageEta p :=
  lt_of_le_of_lt (abs_R_trunc_sub_le_stage_of_inRect k σ p hc hr ht) (stageM_L_err_lt_eta k σ p)

theorem abs_M_trunc_sub_lt_of_inRect {k σ : ℝ} (hk : 0 < k) (_hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let T := (stageT k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |M_trunc k σ B H R T c - M_trunc k σ B H R T (repCode m l r)| < stageEta p := by
  intro B H R T m l
  set c' : ℕ → ℝ := repCode m l r
  have hc' : c' ∈ CodeCube := repCode_mem_codeCube m l r
  have hB : 0 ≤ B := BParam_nonneg σ
  have hT : 0 ≤ T := Nat.cast_nonneg _
  set ε : ℝ := 2 * (stageW k σ p : ℝ) * stageC k σ p *
    (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ)))
  have hε_nn : 0 ≤ ε := by
    have hK_nn : 0 ≤ stageK k σ p := by linarith [stageK_ge_one k σ p]
    have hC_nn : 0 ≤ stageC k σ p := by
      unfold stageC
      have := stageB0_pos k σ p
      positivity
    positivity
  have hpt : ∀ x : ℝ, |m_trunc k B H R T c x - m_trunc k B H R T c' x| ≤ ε := by
    intro x
    unfold m_trunc
    have hKne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
    have hQ1_bdd : BddBelow ((Q_trunc k B H R c x) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) B H R c x t⟩
    have hQ2_bdd : BddBelow ((Q_trunc k B H R c' x) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) B H R c' x t⟩
    have h1 : sInf ((Q_trunc k B H R c x) '' Set.Icc (-T) T) ≤
        sInf ((Q_trunc k B H R c' x) '' Set.Icc (-T) T) + ε := by
      refine sInf_image_le_sInf_image_add hKne hQ1_bdd (fun t ht => ?_)
      have hRdiff := (abs_le.mp (abs_R_trunc_sub_le_stage_of_inRect k σ p hc hr (abs_le.mpr ht))).2
      unfold Q_trunc
      linarith
    have h2 : sInf ((Q_trunc k B H R c' x) '' Set.Icc (-T) T) ≤
        sInf ((Q_trunc k B H R c x) '' Set.Icc (-T) T) + ε := by
      refine sInf_image_le_sInf_image_add hKne hQ2_bdd (fun t ht => ?_)
      have hRdiff := (abs_le.mp (abs_R_trunc_sub_le_stage_of_inRect k σ p hc hr (abs_le.mpr ht))).1
      unfold Q_trunc
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hint1 : IntegrableOn (fun u : ℝ => m_trunc k B H R T c (σ * u)) (Set.Icc (-R) R) stdGauss :=
    ((continuous_m_trunc_in_x hB hT k H R hc).comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun u : ℝ => m_trunc k B H R T c' (σ * u)) (Set.Icc (-R) R) stdGauss :=
    ((continuous_m_trunc_in_x hB hT k H R hc').comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  unfold M_trunc
  rw [← integral_sub hint1 hint2]
  have hnorm := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (-R) R)
    (measure_lt_top stdGauss (Set.Icc (-R) R))
    (f := fun u : ℝ => m_trunc k B H R T c (σ * u) - m_trunc k B H R T c' (σ * u))
    (C := ε) (fun u _ => by rw [Real.norm_eq_abs]; exact hpt (σ * u))
  rw [Real.norm_eq_abs, Measure.real] at hnorm
  have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
    have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hlt := stageM_L_err_lt_eta k σ p
  nlinarith

end Witsenhausen.FiniteRule

