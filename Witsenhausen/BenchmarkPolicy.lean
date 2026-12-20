module
public import Witsenhausen.ShortMix
import all Witsenhausen.FiniteBinUpper
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen.UpperCertificate

variable {ι : Type*}

theorem policy_bins (J : Finset ι) (A B : ι → Set ℝ)
    (ha : ∀ i ∈ J, MeasurableSet (A i)) (hb : ∀ i ∈ J, MeasurableSet (B i))
    {f g : ℝ → ℝ} {L : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x, |f x| ≤ 40) (hL : ∀ y, |g y| ≤ L)
    (hout : ∀ x, 40 < |x| → f x = 0)
    (hcov : ∀ x : ℝ, |x| ≤ 40 → ∀ v : ℝ, |v| ≤ 9 →
      ∃ i ∈ J, x ∈ A i ∧ f x + v ∈ B i) :
    witsCost (1/25) 5 f (fun y => clip40 (g y)) ≤
      (∫ x in Icc (-40:ℝ) 40, sourceDensity x * effort f x) +
      (∑ i ∈ J, ∫ x in Icc (-40:ℝ) 40 ∩ A i, sourceDensity x *
        ∫ y in B i, gaussianPDFReal 0 1 (y-f x) * (f x-g y)^2) + 4/10^12 := by
  let S := Icc (-8:ℝ) 8
  let F (u : ℝ) := effort f (5*u) + risk g (f (5*u))
  let H (i : ι) (u : ℝ) := activeRisk f g (A i) (B i) (5*u)
  have hi := (compact_value hf hg hF).1
  have hu : witsCost (1/25) 5 f (fun y => clip40 (g y)) ≤ ∫ u, F u ∂stdGauss := by
    have ha := compact_admissible hf hg hF
    have hj := ha.2.2.2
    unfold stdGaussProd at hj
    have he := (effort_int hf hF).const_mul (1/25:ℝ)
    rw [witsCost_eq_charges ha, secondCharge, stdGaussProd, integral_prod _ hj]
    unfold F effort risk firstCharge
    rw [integral_add he hj.integral_prod_left, integral_const_mul]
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

theorem policy_upper {f g a : ℝ → ℝ} {L : ℝ}
    (hf : Measurable f) (hg : Measurable g) (ha : Measurable a)
    (hF : ∀ x, |f x| ≤ 40) (hL : ∀ y, |g y| ≤ L)
    (hout : ∀ x, 40 < |x| → f x = 0)
    (hc : ∀ x, |x| ≤ 40 → |a x/16-f x| ≤ 3/16) :
    witsCost (1/25) 5 f (fun y => clip40 (g y)) ≤
      (∫ x in Icc (-40:ℝ) 40, sourceDensity x * effort f x) +
      (∑ j ∈ binIndex, ∫ x in Icc (-40:ℝ) 40 ∩ matching a j, sourceDensity x *
        ∫ y in observationBin j, gaussianPDFReal 0 1 (y-f x) * (f x-g y)^2) + 4/10^12 := by
  apply policy_bins binIndex (matching a) observationBin
    (fun _ _ => measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub ha)) measurable_const)
    (fun _ _ => measurableSet_Icc) hf hg hF hL hout
  intro x hx v hv
  exact bin_coverage (hF x) (hc x hx) hv


noncomputable def benchmarkFirst (x : ℝ) := Encoder.state x - x
noncomputable def benchmarkSecond (y : ℝ) := -clip40 (Decoder.raw y)

theorem benchmark_admissible : controlAdmissible 5 benchmarkFirst benchmarkSecond := by
  rw [controlAdmissible_iff]
  simp only [benchmarkFirst,benchmarkSecond,neg_neg, add_sub_cancel, add_sub_cancel_right, show ∀ x y : ℝ, x+(y-x) = y by intros; ring]
  exact compact_admissible Encoder.state_measurable Decoder.raw_measurable
    (fun x => (Encoder.state_bounds x).1)

open RationalIntegration RationalIntegration.Dense

theorem benchmark_policy_bound :
    controlCost (1/25) 5 benchmarkFirst benchmarkSecond ≤ (halfBound:ℝ) := by
  rw [controlCost_eq_witsCost,← bound_reflected,← bound_eq]
  simp only [benchmarkFirst,benchmarkSecond,neg_neg, add_sub_cancel, add_sub_cancel_right, show ∀ x y : ℝ, x+(y-x) = y by intros; ring]
  unfold total
  push_cast
  apply (policy_upper Encoder.state_measurable Decoder.raw_measurable Encoder.center_measurable
    (fun x => (Encoder.state_bounds x).1) Decoder.raw_bound Encoder.state_zero
    (fun x _ => (Encoder.state_bounds x).2)).trans
  exact add_le_add (add_le_add firstTotal_upper secondTotal_upper) le_rfl

end Witsenhausen.UpperCertificate
