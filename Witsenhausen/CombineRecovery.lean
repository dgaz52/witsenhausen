module

public import Witsenhausen.FirstRecovery
public import Witsenhausen.PrecisionAllocation

@[expose] public section

/-! # Combining a first-action certificate with a sampled decoder -/

open MeasureTheory Filter
namespace Witsenhausen.Numeric
open RationalTables

private theorem state_exact_cap {k : ℚ} (hk : 0 < k) (σ : ℚ) (s : ℕ → Bool) (x : ℝ) :
    |f_min k (BParam σ) (HParam σ) (stringToCode s) x| ≤ 2*|x| + controlCap k σ := by
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hb : |f_min k (BParam σ) (HParam σ) (stringToCode s) x| ≤
      2*|x| + Real.sqrt (DParam σ / k) :=
    minimizer_abs_le hk' (DParam_pos σ).le (R_c_nonneg _ _ _)
      (R_c_zero_le (BParam_nonneg σ) _ (stringToCode_mem_codeCube s))
      (f_min_isMinOn hk' (BParam_nonneg σ) _ (stringToCode_mem_codeCube s) x)
  apply hb.trans
  apply add_le_add_right
  apply le_trans _ (cap_bound hk σ)
  gcongr
  linarith

private theorem paired_tail {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε)
    {g f b d : ℝ → ℝ}
    (hg : ∀ x, |g x| ≤ 2*|x| + controlCap k σ)
    (hf : ∀ x, |f x| ≤ 2*|x| + controlCap k σ)
    (hb : ∀ y, |b y| ≤ 2*|y| + BParam σ + (sampleTolerance ε : ℝ))
    (hd : ∀ y, |d y| ≤ 2*|y| + BParam σ)
    (u v : ℝ) (h : (cutRadius k σ ε:ℝ) < max |u| |v|) :
    |b (g (σ*u)+v) - d (f (σ*u)+v)| ≤ (recoveryFactor k σ:ℝ)*max |u| |v| := by
  have hm := (truncation_spec k σ he).1.trans h.le
  have hc := (Real.sqrt_nonneg _).trans (cap_bound hk σ)
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  have hx : (sampleTolerance ε:ℝ) ≤ 1 := by
    unfold sampleTolerance
    push_cast
    linarith [min_le_right (ε:ℝ) 1]
  have hB : ceilQ (2+2*σ) = BParam σ := params_B k σ 1
  have hbound : |b (g (σ*u)+v) - d (f (σ*u)+v)| ≤
      8*|(σ:ℝ)*u| + 4*|v| + (4*(controlCap k σ:ℝ) + 2*(BParam σ:ℝ) + 1) := by
    apply (abs_sub _ _).trans
    linarith only [hx,hb (g (σ*u)+v),hd (f (σ*u)+v),hg (σ*u),hf (σ*u),
      abs_add_le (g (σ*u)) v,abs_add_le (f (σ*u)) v]
  rw [abs_mul,abs_of_pos hs'] at hbound
  unfold recoveryFactor
  rw [hB]
  push_cast
  linarith only [hbound,mul_le_mul_of_nonneg_left (le_max_left |u| |v|) hs'.le,
    le_max_right |u| |v|,mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 4*(controlCap k σ:ℝ) + 2*(BParam σ:ℝ) + 1 by positivity)]

theorem combine_certificates {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε)
    {p : ℕ} {A : Answer} (h : recoverFirst k σ (firstTolerance k σ ε) p = some A)
    {b : ℝ → ℝ} (hb : ∀ y, |b y| ≤ 2*|y| + BParam σ + (sampleTolerance ε : ℝ))
    (hnear : ∀ s, (∀ i, passes (adaptiveStage k σ) i s = true) →
      ∀ y : ℝ, |y| ≤ (sampleRadius k σ ε : ℝ) →
        |b y - (-g_c (BParam σ) (HParam σ) (stringToCode s) y)| ≤ (sampleTolerance ε:ℝ))
    {a d : ℝ → ℝ} (ha : controlAdmissible σ a d)
    (ho : controlCost k σ a d = controlMinCost k σ) :
    jointError σ (A.first σ) b a d < (ε:ℝ) := by
  obtain ⟨s,hv,hf,hg⟩ := (all_solutions k σ hk hs ha).mp ho
  obtain ⟨hA,hp,herr⟩ := recoverFirst_sound hk hs h ha ho
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  let g := fun x => x + A.first σ x
  let G := g_c (BParam σ) (HParam σ) (stringToCode s)
  let D := fun u : ℝ => g (σ*u) - f (σ*u)
  let Z := fun q : ℝ × ℝ => b (g (σ*q.1) + q.2) - (-G (f (σ*q.1) + q.2))
  let R : ℝ := cutRadius k σ ε
  let M : ℝ := sampleRadius k σ ε
  let L := (M + 2*σ)^2
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  have hc := stringToCode_mem_codeCube s
  have hg0 := state_cap hk hs hp hA
  have hf0 := state_exact_cap hk σ s
  have hval := ((solve_correct k σ hk hs).2.2.2.2.2 s).mpr hv
  rw [controlMinCost_eq_JStar] at hval
  have hpass := (Witsenhausen.stageTest_optimal_iff hk' hs' s).mp hval
  have hi : Integrable (fun u => D u ^ 2) stdGauss := by
    have had := (policyList_sound hk hs hp hA).2.1
    have h1 := (memLp_two_iff_integrable_sq
      (show Measurable (fun u : ℝ => A.first σ (σ*u)) from
        had.1.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mpr had.2.2.1
    have h2 := (memLp_two_iff_integrable_sq
      (show Measurable (fun u : ℝ => a (σ*u)) from
        ha.1.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mpr ha.2.2.1
    apply (h1.sub h2).integrable_sq.congr
    filter_upwards [hf] with u hu
    simp only [Pi.sub_apply,D,g,f,← hu,add_sub_add_left_eq_sub]
  have hlocal (u v : ℝ) (hu : |u| ≤ R) (hv' : |v| ≤ R) :
      |Z (u,v)| ≤ (sampleTolerance ε:ℝ) + L*|D u| := by
    have bound (z : ℝ) (hz : |z| ≤ 2*|(σ:ℝ)*u| + controlCap k σ) : |z+v| ≤ M := by
      rw [abs_mul, abs_of_pos hs'] at hz
      apply (abs_add_le _ _).trans
      linarith only [hz, hv',mul_le_mul_of_nonneg_left hu hs'.le,sampleRadius_spec k σ ε]
    have hgu := bound (g (σ*u)) (hg0 _)
    have hfu := bound (f (σ*u)) (hf0 _)
    have hl := passing_decoder_lipschitz hk' hs' hpass hgu hfu
    rw [add_sub_add_right_eq_sub] at hl
    apply (abs_sub_le _ (-G (g (σ*u)+v)) _).trans
    apply add_le_add (hnear s hv _ hgu)
    rw [neg_sub_neg,abs_sub_comm]
    exact hl
  have hglob := paired_tail (g := g) (f := f) (d := fun z => -G z) hk hs he hg0 hf0 hb
    (fun y => by rw [abs_neg]; exact abs_clippedDecoder_le (BParam_nonneg σ) _ _ _ _)
  have hz := coupled_square_bound (truncation_spec k σ he).1 hi (Z := Z) hlocal hglob
  have hD : (∫ u, D u ^ 2 ∂stdGauss) = ∫ u, (A.first σ (σ*u) - a (σ*u))^2 ∂stdGauss := by
    apply integral_congr_ae
    filter_upwards [hf] with u hu
    simp only [D,g,f,← hu,add_sub_add_left_eq_sub]
  rw [hD] at hz
  apply lt_of_le_of_lt _ (tolerance_spec k σ he herr)
  unfold jointError
  apply add_le_add le_rfl
  apply le_trans _ hz
  have hm := (continuous_g_c_in_y (BParam σ) (HParam σ) hc).measurable
  have heq : d =ᵐ[volume] fun y => -G y := by
    filter_upwards [hg] with y hy
    simpa only [neg_neg] using congrArg Neg.neg hy
  have hd := (observation_ae_iff (f := fun x => x + a x)
    (measurable_id.add ha.1) ha.2.1 hm.neg σ).mpr heq
  have he' : ∀ᵐ q ∂stdGaussProd, (σ:ℝ)*q.1 + a (σ*q.1) = f (σ*q.1) :=
    Measure.quasiMeasurePreserving_fst.ae hf
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [he',hd] with q hq hobs
  rw [hobs,hq]
  rfl

end Witsenhausen.Numeric
