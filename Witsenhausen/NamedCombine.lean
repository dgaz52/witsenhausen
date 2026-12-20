module
public import Witsenhausen.NamedSampling
public import Witsenhausen.EffectiveRecovery

@[expose] public section

/-! Combining real-input certificates with a sampled second action.
Only rational bounds for the effort weight and source scale enter
the tolerance allocation. -/

open MeasureTheory Filter
namespace Witsenhausen.Numeric.Named
open RationalTables

theorem exact_state_cap {k σ : ℝ} {m S : ℚ} (hm : 0 < m) (hkm : (m:ℝ) ≤ k)
    (hS : σ ≤ (S:ℝ)) (s : ℕ → Bool) (x : ℝ) :
    |f_min k (BParam σ) (HParam σ) (stringToCode s) x| ≤ 2*|x| + controlCap m S := by
  have hm' := (Rat.cast_pos (K := ℝ)).mpr hm
  have hk := hm'.trans_le hkm
  have hB : (BParam σ:ℝ) ≤ BParam S :=
    Nat.cast_le.mpr (Nat.ceil_mono (by linarith : 2+2*σ ≤ 2+2*(S:ℝ)))
  have hb : |f_min k (BParam σ) (HParam σ) (stringToCode s) x| ≤
      2*|x| + Real.sqrt (DParam σ / k) :=
    minimizer_abs_le hk (DParam_pos σ).le (R_c_nonneg _ _ _)
      (R_c_zero_le (BParam_nonneg σ) _ (stringToCode_mem_codeCube s))
      (f_min_isMinOn hk (BParam_nonneg σ) _ (stringToCode_mem_codeCube s) x)
  apply hb.trans
  apply add_le_add_right
  apply le_trans _ (cap_bound hm S)
  apply Real.sqrt_le_sqrt
  have hD : DParam σ ≤ DParam S + 4 := by
    unfold DParam
    linarith only [pow_le_pow_left₀ (BParam_nonneg σ) hB 2]
  exact (div_le_div_of_nonneg_right hD hk.le).trans
    (div_le_div_of_nonneg_left (by linarith [DParam_pos (S:ℝ)]) hm' hkm)

theorem admissible_of_cap {σ C K : ℝ} {A B : ℝ → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hg : ∀ x, |x+A x| ≤ 2*|x| + C)
    (hb : ∀ y, |B y| ≤ 2*|y| + K) :
    controlAdmissible σ A B := by
  have hu : MemLp (fun u : ℝ => u) 2 stdGauss :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr integrable_sq_stdGauss
  have hx : MemLp (fun u : ℝ => σ*u) 2 stdGauss := hu.const_mul σ
  have ht : MemLp (fun u => σ*u + A (σ*u)) 2 stdGauss := by
    refine ((hx.norm.const_mul 2).add (memLp_const C)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with u
    simp only [Pi.add_apply,Real.norm_eq_abs]
    exact hg _
  have hi : Integrable (fun u => (A (σ*u))^2) stdGauss := by
    simpa using (ht.sub hx).integrable_sq
  have had : controlAdmissible σ A (fun _ => 0) := by
    refine ⟨hA,measurable_const,hi,?_⟩
    simp only [add_zero]
    exact ht.integrable_sq.comp_fst stdGauss
  exact replace_second had hB hb

private theorem paired_tail {σ : ℝ} {m S ε : ℚ} (hk : 0 < m) (hs : 0 < σ) (hS : σ ≤ S) (he : 0 < ε)
    {g f b d : ℝ → ℝ}
    (hg : ∀ x, |g x| ≤ 2*|x| + controlCap m S)
    (hf : ∀ x, |f x| ≤ 2*|x| + controlCap m S)
    (hb : ∀ y, |b y| ≤ 2*|y| + BParam S + (sampleTolerance ε : ℝ))
    (hd : ∀ y, |d y| ≤ 2*|y| + BParam S)
    (u v : ℝ) (h : (cutRadius m S ε:ℝ) < max |u| |v|) :
    |b (g (σ*u)+v) - d (f (σ*u)+v)| ≤ (recoveryFactor m S:ℝ)*max |u| |v| := by
  have hm := (truncation_spec m S he).1.trans h.le
  have hc := (Real.sqrt_nonneg _).trans (cap_bound hk S)
  have hx : (sampleTolerance ε:ℝ) ≤ 1 := by
    unfold sampleTolerance
    push_cast
    linarith [min_le_right (ε:ℝ) 1]
  have hB : ceilQ (2+2*S) = BParam S := params_B m S 1
  have hbound : |b (g (σ*u)+v) - d (f (σ*u)+v)| ≤
      8*|(σ:ℝ)*u| + 4*|v| + (4*(controlCap m S:ℝ) + 2*(BParam S:ℝ) + 1) := by
    apply (abs_sub _ _).trans
    linarith only [hx,hb (g (σ*u)+v),hd (f (σ*u)+v),hg (σ*u),hf (σ*u),
      abs_add_le (g (σ*u)) v,abs_add_le (f (σ*u)) v]
  rw [abs_mul,abs_of_pos hs] at hbound
  unfold recoveryFactor
  rw [hB]
  push_cast
  linarith only [hbound,mul_le_mul_of_nonneg_left (le_max_left |u| |v|) hs.le,
    mul_le_mul_of_nonneg_right hS ((abs_nonneg u).trans (le_max_left |u| |v|)),
    le_max_right |u| |v|,mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 4*(controlCap m S:ℝ) + 2*(BParam S:ℝ) + 1 by positivity)]


theorem combine {k σ : ℝ} {nameK nameS : ℚ → ℚ}
    (hk : 0 < k) (hs : 0 < σ) (hnK : Names nameK k) (hnS : Names nameS σ)
    (huniq : Unique k σ) {m S ε : ℚ} (hm : 0 < m)
    (hkm : (m:ℝ) ≤ k) (hS : σ ≤ (S:ℝ)) (he : 0 < ε)
    {A a d : ℝ → ℝ} (hA : Measurable A)
    (hcap : ∀ x, |x + A x| ≤ 2*|x| + controlCap m S)
    (ha : controlAdmissible σ a d)
    (ho : controlCost k σ a d = controlMinCost k σ)
    (herr : (∫ u, (A (σ*u) - a (σ*u))^2 ∂stdGauss) < (firstTolerance m S ε:ℝ)) :
    let B := sample hk hs hnK hnS huniq S (sampleRadius m S ε)
      (sampleTolerance ε) (sampleTolerance_pos he)
    controlAdmissible σ A B.eval ∧ jointError σ A B.eval a d < (ε:ℝ) := by
  intro B
  obtain ⟨s,hpass,hf,hg⟩ := (all_optimal_controls hk hs ha).mp ho
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  let g := fun x => x + A x
  let G := g_c (BParam σ) (HParam σ) (stringToCode s)
  let D := fun u : ℝ => g (σ*u) - f (σ*u)
  let Z := fun q : ℝ × ℝ => B.eval (g (σ*q.1) + q.2) - (-G (f (σ*q.1) + q.2))
  let R : ℝ := cutRadius m S ε
  let M : ℝ := sampleRadius m S ε
  let L := (M + 2*S)^2
  have hc := stringToCode_mem_codeCube s
  have hg0 := hcap
  have hf0 := exact_state_cap hm hkm hS s
  have hBB : (BParam σ:ℝ) ≤ BParam S :=
    Nat.cast_le.mpr (Nat.ceil_mono (by linarith : 2+2*σ ≤ 2+2*(S:ℝ)))
  have hb := sample_bound hk hs hnK hnS huniq S hS (sampleRadius m S ε)
    (sampleTolerance ε) (sampleTolerance_pos he)
  have hnear := sample_path hk hs hnK hnS huniq S hS (sampleRadius m S ε)
    (sampleTolerance ε) (sampleTolerance_pos he) ha ho s hpass hg
  have had : controlAdmissible σ A B.eval := admissible_of_cap
    (K := (BParam S:ℝ) + (sampleTolerance ε:ℝ)) hA B.measurable hcap
    (fun y => by rw [← add_assoc]; exact hb y)
  refine ⟨had,?_⟩
  have hi : Integrable (fun u => D u ^ 2) stdGauss := by
    have h1 := (memLp_two_iff_integrable_sq
      (show Measurable (fun u : ℝ => A (σ*u)) from
        had.1.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mpr had.2.2.1
    have h2 := (memLp_two_iff_integrable_sq
      (show Measurable (fun u : ℝ => a (σ*u)) from
        ha.1.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mpr ha.2.2.1
    apply (h1.sub h2).integrable_sq.congr
    filter_upwards [hf] with u hu
    simp only [Pi.sub_apply,D,g,f,← hu,add_sub_add_left_eq_sub]
  have hlocal (u v : ℝ) (hu : |u| ≤ R) (hv' : |v| ≤ R) :
      |Z (u,v)| ≤ (sampleTolerance ε:ℝ) + L*|D u| := by
    have bound (z : ℝ) (hz : |z| ≤ 2*|(σ:ℝ)*u| + controlCap m S) : |z+v| ≤ M := by
      rw [abs_mul, abs_of_pos hs] at hz
      apply (abs_add_le _ _).trans
      linarith only [hz, hv',mul_le_mul_of_nonneg_left hu hs.le,
        mul_le_mul_of_nonneg_right hS (show 0 ≤ R by unfold R; positivity),sampleRadius_spec m S ε]
    have hgu := bound (g (σ*u)) (hg0 _)
    have hfu := bound (f (σ*u)) (hf0 _)
    have hl := passing_decoder_lipschitz hk hs hpass hgu hfu
    rw [add_sub_add_right_eq_sub] at hl
    apply (abs_sub_le _ (-G (g (σ*u)+v)) _).trans
    apply add_le_add (hnear _ hgu)
    rw [neg_sub_neg,abs_sub_comm]
    exact hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ M+2*σ)
      (by linarith : M+2*σ ≤ M+2*S) 2) (abs_nonneg _))
  have hglob := paired_tail (g := g) (f := f) (d := fun z => -G z) hm hs hS he hg0 hf0 hb
    (fun y => by
      rw [abs_neg]
      exact (abs_clippedDecoder_le (BParam_nonneg σ) _ _ _ _).trans (add_le_add le_rfl hBB))
  have hz := coupled_square_bound (truncation_spec m S he).1 hi (Z := Z) hlocal hglob
  have hD : (∫ u, D u ^ 2 ∂stdGauss) = ∫ u, (A (σ*u) - a (σ*u))^2 ∂stdGauss := by
    apply integral_congr_ae
    filter_upwards [hf] with u hu
    simp only [D,g,f,← hu,add_sub_add_left_eq_sub]
  rw [hD] at hz
  apply lt_of_le_of_lt _ (tolerance_spec m S he herr)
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


noncomputable def clipped (m S : ℚ) (σ : ℝ) (A : Answer) (x : ℝ) :=
  let C := 2*|x| + (controlCap m S:ℝ)
  max (-C) (min C (x + A.first σ x)) - x

theorem clipped_measurable (m S : ℚ) {σ : ℝ} {A : Answer} (hA : Measurable (A.first σ)) :
    Measurable (clipped m S σ A) := by
  unfold clipped
  have h : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  fun_prop

theorem clipped_cap {m : ℚ} (hm : 0 < m) (S : ℚ) (σ : ℝ) (A : Answer) (x : ℝ) :
    |x + clipped m S σ A x| ≤ 2*|x| + controlCap m S := by
  have hc := (Real.sqrt_nonneg _).trans (cap_bound hm S)
  unfold clipped
  dsimp only
  rw [add_sub_cancel,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith [abs_nonneg x]) (min_le_left _ _)⟩

private theorem raw_first_integrable {σ : ℝ} {A : Answer} (hA : Measurable (A.first σ)) :
    Integrable (fun u => (A.first σ (σ*u))^2) stdGauss := by
  let row := fun i : ℕ => |((A.rows[i]?.getD 0 : ℚ):ℝ)|
  let C := ∑ i ∈ Finset.range (A.rows.length+1), row i
  have hcap (x : ℝ) : |x + A.first σ x| ≤ 2*|x| + C := by
    unfold Answer.first
    rw [add_sub_cancel]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    split
    · exact Finset.single_le_sum (f := row) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (show min _ (A.rows.length-1) < A.rows.length+1 by omega))
    · rw [abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := admissible_of_cap (σ := σ) (K := 0) (B := fun _ => 0)
    hA measurable_const hcap (fun y => by rw [abs_zero]; positivity)
  exact h.2.2.1

private theorem clamp_error (x y C : ℝ) (hy : |y| ≤ C) :
    (max (-C) (min C x)-y)^2 ≤ (x-y)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases le_or_gt x (-C) with h|h
  · rw [min_eq_right (by linarith : x ≤ C), max_eq_left h]
    nlinarith
  rcases le_or_gt x C with h'|h'
  · rw [min_eq_right h',max_eq_right h.le]
  rw [min_eq_left h'.le,max_eq_right (by linarith : -C ≤ C)]
  nlinarith

theorem clipped_error {k σ : ℝ} {m S : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hm : 0 < m) (hkm : (m:ℝ) ≤ k) (hS : σ ≤ (S:ℝ))
    {A : Answer} {a b : ℝ → ℝ} (hA : Measurable (A.first σ))
    (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    (∫ u, (clipped m S σ A (σ*u)-a (σ*u))^2 ∂stdGauss) ≤
      (∫ u, (A.first σ (σ*u)-a (σ*u))^2 ∂stdGauss) := by
  have h1 := (memLp_two_iff_integrable_sq
    (show Measurable (fun u : ℝ => A.first σ (σ*u)) from
      hA.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mpr
    (raw_first_integrable hA)
  have h2 := (memLp_two_iff_integrable_sq
    (show Measurable (fun u : ℝ => a (σ*u)) from
      ha.1.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mpr ha.2.2.1
  obtain ⟨s,_,hf,_⟩ := (all_optimal_controls hk hs ha).mp ho
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (h1.sub h2).integrable_sq ?_
  filter_upwards [hf] with u hu
  have ht : |σ*u + a (σ*u)| ≤ 2*|σ*u| + controlCap m S := by
    rw [hu]
    exact exact_state_cap hm hkm hS s _
  have h := clamp_error (σ*u+A.first σ (σ*u)) _ _ ht
  rw [add_sub_add_left_eq_sub,← sub_sub] at h
  exact h

theorem combine_clipped {k σ : ℝ} {f g : ℚ → ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hf : Names f k) (hg : Names g σ) (hu : Unique k σ)
    {m K S ε : ℚ} (hm : 0 < m) (hkm : (m:ℝ) ≤ k)
    (hK : k ≤ (K:ℝ)) (hS : σ ≤ (S:ℝ)) (he : 0 < ε)
    {A : Answer} {a b : ℝ → ℝ} (hA : Measurable (A.first σ))
    (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ)
    (herr : (∫ u, (A.first σ (σ*u) - a (σ*u))^2 ∂stdGauss) <
      (firstTolerance m S (pairTolerance K S ε):ℝ)) :
    let δ := pairTolerance K S ε
    let hδ : 0 < δ := pairTolerance_pos (Rat.cast_pos.mp (hk.trans_le hK)) he
    let B := sample hk hs hf hg hu S (sampleRadius m S δ)
      (sampleTolerance δ) (sampleTolerance_pos hδ)
    controlAdmissible σ (clipped m S σ A) B.eval ∧
    jointError σ (clipped m S σ A) B.eval a b < (ε:ℝ) ∧
    controlCost k σ (clipped m S σ A) B.eval < controlMinCost k σ + (ε:ℝ) := by
  intro δ hδ B
  obtain ⟨had,herr'⟩ := combine hk hs hf hg hu hm hkm hS hδ
    (clipped_measurable m S hA) (clipped_cap hm S σ A) ha ho
    ((clipped_error hk hs hm hkm hS hA ha ho).trans_lt herr)
  have hc : (δ:ℝ) = min (ε:ℝ) ((ε:ℝ) / (2*(1+2*((K:ℝ)*S^2+1)/ε)*(K+2))) := by
    unfold δ pairTolerance
    push_cast
    rfl
  refine ⟨had,herr'.trans_le (hc.le.trans (min_le_left _ _)),?_⟩
  have he' := (Rat.cast_pos (K := ℝ)).mpr he
  apply joint_cost_tolerance hk.le he' had ha ho
  apply (herr'.le.trans (hc.le.trans (min_le_right _ _))).trans
  have hK' := hk.trans_le hK
  have hS' := hs.trans_le hS
  apply div_le_div_of_nonneg_left he'.le (by positivity)
  gcongr

end Witsenhausen.Numeric.Named
