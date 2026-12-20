module
public import Witsenhausen.UpperTails
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

/-! Finite observation windows bound the risk of a clipped decoder. -/

noncomputable def clip40 (x : ℝ) := max (-40) (min 40 x)

lemma clip40_bound (x : ℝ) : |clip40 x| ≤ 40 := by
  unfold clip40
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip40_measurable : Measurable clip40 := by unfold clip40; fun_prop

lemma clip40_loss {t : ℝ} (ht : |t| ≤ 40) (x : ℝ) :
    (t - clip40 x)^2 ≤ (t-x)^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  unfold clip40
  rcases le_or_gt x (-40) with h|h
  · rw [min_eq_right (by linarith : x ≤ 40), max_eq_left h]
    nlinarith
  rcases le_or_gt x 40 with h'|h'
  · rw [min_eq_right h', max_eq_right h.le]
  rw [min_eq_left h'.le, max_eq_right (by norm_num : (-40:ℝ) ≤ 40)]
  nlinarith

lemma bounded_loss {L t x : ℝ} (ht : |t| ≤ 40) (hx : |x| ≤ L) :
    (t-x)^2 ≤ (40+L)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ht hx)) 2

lemma clipped_loss_bound {t : ℝ} (ht : |t| ≤ 40) (x : ℝ) :
    (t-clip40 x)^2 ≤ 6400 :=
  (bounded_loss ht (clip40_bound x)).trans (by norm_num)

noncomputable def binLoss (g : ℝ → ℝ) (B : Set ℝ) (t v : ℝ) :=
  B.indicator (fun y => (t-g y)^2) (t+v)

noncomputable def binRisk (g : ℝ → ℝ) (B : Set ℝ) (t : ℝ) :=
  ∫ v, binLoss g B t v ∂stdGauss

lemma binLoss_bounds {t L : ℝ} {g : ℝ → ℝ} (hg : ∀ y, |g y| ≤ L)
    (ht : |t| ≤ 40) (B : Set ℝ) (v : ℝ) :
    0 ≤ binLoss g B t v ∧ binLoss g B t v ≤ (40+L)^2 := by
  unfold binLoss Set.indicator
  split
  · exact ⟨sq_nonneg _, bounded_loss ht (hg _)⟩
  · exact ⟨le_rfl,sq_nonneg _⟩

lemma binLoss_int {t L : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hL : ∀ y, |g y| ≤ L) (ht : |t| ≤ 40) {B : Set ℝ} (hb : MeasurableSet B) :
    Integrable (binLoss g B t) stdGauss := by
  have hm : Measurable (binLoss g B t) := by
    unfold binLoss
    exact ((measurable_const.sub hg).pow_const (2:ℕ)).indicator hb |>.comp
      (measurable_const.add measurable_id)
  refine (integrable_const ((40+L)^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with v
  obtain ⟨hl,hu⟩ := binLoss_bounds hL ht B v
  rw [Real.norm_of_nonneg hl]
  exact hu

lemma binRisk_bounds {t L : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hL : ∀ y, |g y| ≤ L) (ht : |t| ≤ 40) {B : Set ℝ} (hb : MeasurableSet B) :
    0 ≤ binRisk g B t ∧ binRisk g B t ≤ (40+L)^2 := by
  refine ⟨integral_nonneg (fun v => (binLoss_bounds hL ht B v).1),?_⟩
  simpa [binRisk] using integral_mono (binLoss_int hg hL ht hb)
    (integrable_const ((40+L)^2)) (fun v => (binLoss_bounds hL ht B v).2)

lemma binRisk_measurable {g : ℝ → ℝ} (hg : Measurable g) {B : Set ℝ}
    (hb : MeasurableSet B) : Measurable (binRisk g B) := by
  have h : Measurable (fun p : ℝ × ℝ => binLoss g B p.1 p.2) := by
    have hB : MeasurableSet {p : ℝ × ℝ | p.1+p.2 ∈ B} :=
      (measurable_fst.add measurable_snd) hb
    have he (p : ℝ × ℝ) : binLoss g B p.1 p.2 =
        {q : ℝ × ℝ | q.1+q.2 ∈ B}.indicator
          (fun q => (q.1-g (q.1+q.2))^2) p := by
      by_cases h : p.1+p.2 ∈ B <;> simp [binLoss,Set.indicator,h]
    simp_rw [he]
    exact Measurable.indicator (by fun_prop) hB
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The bin is in observation coordinates, with no scaling of the decoder. -/
lemma binRisk_eq (g : ℝ → ℝ) {B : Set ℝ} (hb : MeasurableSet B) (t : ℝ) :
    binRisk g B t = ∫ y in B, gaussianPDFReal 0 1 (y-t) * (t-g y)^2 := by
  unfold binRisk
  rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul]
  rw [← integral_indicator hb, ← integral_add_left_eq_self
    (B.indicator fun y => gaussianPDFReal 0 1 (y-t) * (t-g y)^2) t]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases h : t+v ∈ B <;> simp [binLoss, h]

lemma clipped_loss_int {t : ℝ} (ht : |t| ≤ 40) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun v => (t-clip40 (g (t+v)))^2) stdGauss := by
  have hm := clip40_measurable
  refine (integrable_const 6400).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact clipped_loss_bound ht _

/-- Any collection of observation bins covering the nine-unit noise
window suffices. Overlapping bins cause no problem for the upper bound. -/
theorem covered_risk {ι : Type*} (J : Finset ι) (B : ι → Set ℝ)
    (hb : ∀ i ∈ J, MeasurableSet (B i)) {t L : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hL : ∀ y, |g y| ≤ L) (ht : |t| ≤ 40)
    (hcover : ∀ v : ℝ, |v| ≤ 9 → ∃ i ∈ J, t+v ∈ B i) :
    (∫ v, (t-clip40 (g (t+v)))^2 ∂stdGauss) ≤
      (∑ i ∈ J, binRisk g (B i) t) + 1/10^13 := by
  let S := {v : ℝ | 9 < |v|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hi (i : ι) (h : i ∈ J) : Integrable (binLoss g (B i) t) stdGauss :=
    binLoss_int hg hL ht (hb i h)
  have hj := integrable_finsetSum J hi
  have hk := (integrable_const (μ := stdGauss) (6400:ℝ)).indicator hS
  have h (v : ℝ) : (t-clip40 (g (t+v)))^2 ≤
      (∑ i ∈ J, binLoss g (B i) t v) + S.indicator (fun _ => (6400:ℝ)) v := by
    have hn (i : ι) (_hi : i ∈ J) := (binLoss_bounds hL ht (B i) v).1
    rcases le_or_gt |v| 9 with hv|hv
    · obtain ⟨i,hi,hv'⟩ := hcover v hv
      rw [Set.indicator_of_notMem (show v ∉ S from not_lt.mpr hv), add_zero]
      refine le_trans ?_ (Finset.single_le_sum hn hi)
      rw [binLoss, Set.indicator_of_mem hv']
      exact clip40_loss ht _
    · rw [Set.indicator_of_mem (show v ∈ S from hv)]
      exact le_add_of_nonneg_of_le (Finset.sum_nonneg hn) (clipped_loss_bound ht _)
  apply le_trans (integral_mono (clipped_loss_int ht hg) (hj.add hk) h)
  simp only [Pi.add_apply]
  rw [integral_add hj hk, integral_finsetSum J hi, integral_indicator hS, setIntegral_const,
    smul_eq_mul, mul_comm _ (6400:ℝ)]
  exact add_le_add le_rfl noise_tail

end UpperCertificate
end Witsenhausen

