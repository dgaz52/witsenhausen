module
public import Witsenhausen.ObservationBins
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

/-! The two bounded integrals in the finite-bin upper certificate. -/

noncomputable def sourceDensity (x : ℝ) := gaussianPDFReal 0 1 (x/5) / 5

noncomputable def effort (f : ℝ → ℝ) (x : ℝ) := 1/25 * (f x-x)^2

noncomputable def risk (g : ℝ → ℝ) (t : ℝ) :=
  ∫ v, (t-clip40 (g (t+v)))^2 ∂stdGauss

private lemma effort_int {f : ℝ → ℝ} (hf : Measurable f) (hF : ∀ x, |f x| ≤ 40) :
    Integrable (fun u => (f (5*u)-5*u)^2) stdGauss := by
  have hi : Integrable (fun u => 3200 + 50 * u^2) stdGauss :=
    (integrable_const _).add (integrable_sq_stdGauss.const_mul _)
  refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hF (5*u)) 2
  rw [sq_abs] at ht
  nlinarith only [ht, sq_nonneg (f (5*u)+5*u)]

private lemma compact_admissible {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hF : ∀ x, |f x| ≤ 40) :
    Admissible 5 f (fun y => clip40 (g y)) := by
  have hc := clip40_measurable
  refine ⟨hf,hc.comp hg,effort_int hf hF,?_⟩
  refine (integrable_const 6400).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact clipped_loss_bound (hF _) _

private lemma compact_value {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hF : ∀ x, |f x| ≤ 40) :
    Integrable (fun u => effort f (5*u) + risk g (f (5*u))) stdGauss ∧
    controlMinCost (1/25) 5 ≤ ∫ u, effort f (5*u) + risk g (f (5*u)) ∂stdGauss := by
  have ha := compact_admissible hf hg hF
  have hi := ha.2.2.2
  unfold stdGaussProd at hi
  have he := (effort_int hf hF).const_mul (1/25:ℝ)
  refine ⟨he.add hi.integral_prod_left,?_⟩
  rw [controlMinCost_eq_JStar]
  apply le_trans (JStar_le_witsCost (by norm_num) ha)
  rw [witsCost_eq_charges ha, secondCharge, stdGaussProd, integral_prod _ hi]
  unfold effort risk firstCharge
  rw [integral_add he hi.integral_prod_left, integral_const_mul]

private lemma outside {f g : ℝ → ℝ} (hout : ∀ x, 40 < |x| → f x = 0)
    (hg : Measurable g) (u : ℝ) (hu : 8 < |u|) :
    effort f (5*u) + risk g (f (5*u)) ≤ u^2 + 1600 := by
  have hx : 40 < |5*u| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5)]; linarith
  unfold effort
  rw [hout _ hx, show (1:ℝ)/25*(0-5*u)^2 = u^2 by ring]
  apply add_le_add le_rfl
  have hp (v : ℝ) : ((0:ℝ)-clip40 (g (0+v)))^2 ≤ 1600 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (clip40_bound (g (0+v))) 2
    rw [sq_abs] at h
    rw [zero_sub, neg_sq]
    exact h.trans (by norm_num)
  simpa [risk] using integral_mono (clipped_loss_int (t := 0) (by norm_num) hg)
    (integrable_const (1600:ℝ)) hp

private lemma source_scale (F : ℝ → ℝ) :
    (∫ u in Icc (-8:ℝ) 8, F (5*u) ∂stdGauss) =
      ∫ x in Icc (-40:ℝ) 40, sourceDensity x * F x := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul]
  let G := (Icc (-40:ℝ) 40).indicator (fun x => sourceDensity x * F x)
  have he : (fun u => gaussianPDFReal 0 1 u *
      (Icc (-8:ℝ) 8).indicator (fun v => F (5*v)) u) = fun u => 5 * G (5*u) := by
    funext u
    by_cases h : u ∈ Icc (-8:ℝ) 8
    · have h' : 5*u ∈ Icc (-40:ℝ) 40 := ⟨by linarith [h.1],by linarith [h.2]⟩
      unfold G
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h', sourceDensity,
        show 5*u/5 = u by ring]
      ring
    · have h' : 5*u ∉ Icc (-40:ℝ) 40 := fun hu =>
        h ⟨by linarith [hu.1],by linarith [hu.2]⟩
      simp [G,h,h']
  rw [he, integral_const_mul, Measure.integral_comp_mul_left G 5, smul_eq_mul]
  change 5 * (|(5:ℝ)⁻¹| * ∫ x, G x) = ∫ x, G x
  rw [abs_of_pos (by norm_num : 0 < (5:ℝ)⁻¹)]
  ring

variable {ι : Type*}

noncomputable def activeRisk (f g : ℝ → ℝ) (A B : Set ℝ) (x : ℝ) :=
  A.indicator (fun z => binRisk g B (f z)) x

private lemma active_int {f g : ℝ → ℝ} {A B : Set ℝ} {L : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hF : ∀ x, |f x| ≤ 40)
    (hL : ∀ y, |g y| ≤ L) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Integrable (fun u => activeRisk f g A B (5*u)) stdGauss := by
  have hm := ((binRisk_measurable hg hb).comp hf).indicator ha
  refine (integrable_const ((40+L)^2)).mono'
    (hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
  filter_upwards with u
  change ‖activeRisk f g A B (5*u)‖ ≤ _
  unfold activeRisk
  by_cases h : 5*u ∈ A
  · obtain ⟨h1,h2⟩ := binRisk_bounds hg hL (hF (5*u)) hb
    rw [Set.indicator_of_mem h, Real.norm_of_nonneg h1]
    exact h2
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact sq_nonneg _

private lemma active_bound (J : Finset ι) (A B : ι → Set ℝ)
    (hb : ∀ i ∈ J, MeasurableSet (B i)) {f g : ℝ → ℝ} {L : ℝ}
    (hg : Measurable g) (hF : ∀ x, |f x| ≤ 40) (hL : ∀ y, |g y| ≤ L)
    (x : ℝ) (hcov : ∀ v : ℝ, |v| ≤ 9 → ∃ i ∈ J, x ∈ A i ∧ f x + v ∈ B i) :
    risk g (f x) ≤ (∑ i ∈ J, activeRisk f g (A i) (B i) x) + 1/10^13 := by
  classical
  let I := J.filter (fun i => x ∈ A i)
  have h : ∀ v : ℝ, |v| ≤ 9 → ∃ i ∈ I, f x + v ∈ B i := by
    intro v hv
    obtain ⟨i,hi,hx,hy⟩ := hcov v hv
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,hy⟩
  refine (covered_risk I B (fun i hi => hb i (Finset.mem_filter.mp hi).1)
    hg hL (hF x) h).trans_eq ?_
  unfold I
  rw [Finset.sum_filter]
  simp [activeRisk, Set.indicator]

/-- Upper estimate for any bounded measurable encoder of support in
`[-40,40]` and a bounded raw decoder. The actual policy clips the
decoder to `[-40,40]`. Each rectangle uses a source set and an
observation bin, and the rectangles need only cover the nine-unit
noise window over the source support. -/
theorem finite_bin_upper (J : Finset ι) (A B : ι → Set ℝ)
    (ha : ∀ i ∈ J, MeasurableSet (A i)) (hb : ∀ i ∈ J, MeasurableSet (B i))
    {f g : ℝ → ℝ} {L : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x, |f x| ≤ 40) (hL : ∀ y, |g y| ≤ L)
    (hout : ∀ x, 40 < |x| → f x = 0)
    (hcov : ∀ x : ℝ, |x| ≤ 40 → ∀ v : ℝ, |v| ≤ 9 →
      ∃ i ∈ J, x ∈ A i ∧ f x + v ∈ B i) :
    controlMinCost (1/25) 5 ≤
      (∫ x in Icc (-40:ℝ) 40, sourceDensity x * effort f x) +
      (∑ i ∈ J, ∫ x in Icc (-40:ℝ) 40 ∩ A i, sourceDensity x *
        ∫ y in B i, gaussianPDFReal 0 1 (y-f x) * (f x-g y)^2) + 4/10^12 := by
  let S := Icc (-8:ℝ) 8
  let F (u : ℝ) := effort f (5*u) + risk g (f (5*u))
  let H (i : ι) (u : ℝ) := activeRisk f g (A i) (B i) (5*u)
  obtain ⟨hi,hu⟩ := compact_value hf hg hF
  have he : Integrable (fun u => effort f (5*u)) stdGauss :=
    (effort_int hf hF).const_mul _
  have hj (i : ι) (hi : i ∈ J) : Integrable (H i) stdGauss :=
    active_int hf hg hF hL (ha i hi) (hb i hi)
  have hk := integrable_finsetSum J hj
  have hc := integrable_const (μ := stdGauss) (1/10^13:ℝ)
  have ht : (∫ u in Sᶜ, F u ∂stdGauss) ≤ 3/10^12 := by
    rw [show Sᶜ = {u : ℝ | 8 < |u|} by
      ext u; simp only [S,mem_compl_iff,mem_Icc,mem_ofPred_eq,← abs_le,not_le]]
    exact (setIntegral_mono_on hi.integrableOn
      (integrable_sq_stdGauss.add (integrable_const 1600)).integrableOn
      (measurableSet_lt measurable_const continuous_abs.measurable)
      (fun u h => outside hout hg u h)).trans source_tail
  have hm : (∫ u in S, F u ∂stdGauss) ≤ (∫ u in S, effort f (5*u) ∂stdGauss) +
      (∑ i ∈ J, ∫ u in S, H i u ∂stdGauss) + 1/10^13 := by
    have hb' : Integrable (fun u => effort f (5*u) + (∑ i ∈ J, H i u) + 1/10^13) stdGauss :=
      (he.add hk).add hc
    apply le_trans (setIntegral_mono_on hi.integrableOn hb'.integrableOn measurableSet_Icc ?_)
    · have hl : IntegrableOn (fun u => effort f (5*u) + ∑ i ∈ J, H i u) S stdGauss :=
        (he.add hk).integrableOn
      rw [integral_add hl hc.integrableOn, integral_add he.integrableOn hk.integrableOn,
        integral_finsetSum J (fun i h => (hj i h).integrableOn (s := S))]
      apply add_le_add le_rfl
      simp
    · intro u hu'
      have hx : |5*u| ≤ 40 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5)]
        linarith [abs_le.mpr hu']
      rw [add_assoc]
      exact add_le_add le_rfl (active_bound J A B hb hg hF hL _ (hcov _ hx))
  have hrow (i : ι) (hi : i ∈ J) :
      (∫ u in S, H i u ∂stdGauss) =
        ∫ x in Icc (-40:ℝ) 40 ∩ A i, sourceDensity x *
          ∫ y in B i, gaussianPDFReal 0 1 (y-f x) * (f x-g y)^2 := by
    unfold S H
    rw [source_scale, ← setIntegral_indicator (ha i hi)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A i
    · simp [activeRisk,hx,binRisk_eq _ (hb i hi)]
    · simp [activeRisk,hx]
  apply hu.trans
  rw [← integral_add_compl (s := S) measurableSet_Icc hi]
  rw [Finset.sum_congr rfl hrow] at hm
  unfold S at hm
  rw [source_scale] at hm
  exact (add_le_add hm ht).trans (by linarith)

end UpperCertificate
end Witsenhausen

