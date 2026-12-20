module

public import Solution

@[expose] public section

/-!
# A finite-test sufficient condition for essential uniqueness

At a rational observation, compare certified intervals for the decoder outputs
of all streams passing through the current stage. A separate stage may be chosen for each observation and requested width. If the
diameter can be made arbitrarily small at arbitrarily late stages, then all
optimal controls agree up to null sets. The criterion permits different bit
streams and even different coefficient sequences for the same decoder.
-/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open RationalTables

/-- Compute a rational enclosure of the second control corresponding to a stream.
Only the rectangle coordinates at this stage are needed for the evaluation. -/
def decoderBox (k σ y : ℚ) (p : ℕ) (s : ℕ → Bool) : ℚ × ℚ :=
  let z := params k σ p
  let a := adaptiveStage k σ p
  let answer : Answer := ⟨0,z.B,z.H,z.R,a.m,a.l,a.rect s,[]⟩
  answer.secondControl y (answer.evaluationDegree y p)

/-- At each stage these tests and enclosures depend only on finite prefixes. -/
def decoderSpread (k σ y ε : ℚ) (p : ℕ) : Prop :=
  ∀ s t : ℕ → Bool,
    (∀ i ≤ p, passes (adaptiveStage k σ) i s = true) →
    (∀ i ≤ p, passes (adaptiveStage k σ) i t = true) →
    (decoderBox k σ y p s).2 - (decoderBox k σ y p t).1 < ε

/-- No rate of collapse or isolation margin is assumed. -/
def decoderCollapse (k σ : ℚ) : Prop :=
  ∀ y ε : ℚ, 0 < ε → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ decoderSpread k σ y ε p

private theorem representative_limit {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (s : ℕ → Bool) (y : ℚ) :
    Tendsto (fun p => g_c (BParam σ) (HParam σ)
      (stageRepCode (adaptiveStage k σ p).m (adaptiveStage k σ p).l s) y)
      atTop (𝓝 (g_c (BParam σ) (HParam σ) (stringToCode s) y)) := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  rw [← tables_eq k σ hk hs]
  have hm := FiniteRule.tendsto_stageM_atTop hk' hs'
  have hl := FiniteRule.tendsto_stageL_atTop hk' hs'
  have hc := tendsto_stageRepCode_of_prefix_stabilizes
    (s_n := fun _ => s) (sStar := s) (fun _ => ⟨0, fun _ _ _ _ => rfl⟩) hm hl
  exact (continuousOn_g_c_code (BParam σ) (HParam σ) y).continuousWithinAt
    (stringToCode_mem_codeCube s) |>.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall fun _ =>
      stageRepCode_mem_codeCube _ _ _⟩)

private theorem rectangle_eq (a : Stage) (s : ℕ → Bool) :
    repCode a.m a.l (a.rect s) = stageRepCode a.m a.l s := by
  ext j
  unfold repCode stageRepCode Stage.rect repCoord dyadicMidpoint
  by_cases hj : j < a.m + 1
  · have hj' : j ≤ a.m := Nat.lt_succ_iff.mp hj
    simp only [hj, hj', ↓reduceDIte, ↓reduceIte]
  · have hj' : ¬ j ≤ a.m := by omega
    simp only [hj, hj', ↓reduceDIte, ↓reduceIte]

theorem decoderBox_spec (k σ y : ℚ) (p : ℕ) (s : ℕ → Bool) :
    let a := adaptiveStage k σ p
    let z := decoderBox k σ y p s
    let u := -g_c (BParam σ) (HParam σ) (stageRepCode a.m a.l s) y
    (z.1 : ℝ) ≤ u ∧ u ≤ (z.2 : ℝ) ∧ z.2 - z.1 < 1 / 2^p := by
  let z := params k σ p
  let a := adaptiveStage k σ p
  let answer : Answer := ⟨0,z.B,z.H,z.R,a.m,a.l,a.rect s,[]⟩
  have h : answer.second y = -g_c (BParam σ) (HParam σ)
      (stageRepCode a.m a.l s) y := by
    change -g_c (params k σ p).B (params k σ p).H (repCode a.m a.l (a.rect s)) y = _
    rw [params_B, params_H, rectangle_eq]
  have e := (evaluate_controls answer σ 0 y p).2
  rw [h] at e
  exact e

private theorem decoder_le {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (h : decoderCollapse k σ) {s t : ℕ → Bool}
    (ha : ∀ p, passes (adaptiveStage k σ) p s = true)
    (hb : ∀ p, passes (adaptiveStage k σ) p t = true) (y : ℚ) :
    g_c (BParam σ) (HParam σ) (stringToCode s) y ≤
      g_c (BParam σ) (HParam σ) (stringToCode t) y := by
  by_contra! hgt
  obtain ⟨ε, hε, hgap⟩ := exists_rat_btwn (sub_pos.mpr hgt)
  have ht := (representative_limit hk hs s y).sub (representative_limit hk hs t y)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (Ioi_mem_nhds hgap))
  obtain ⟨p,hp,hpq⟩ := h y ε (by exact_mod_cast hε) N
  have hu := (decoderBox_spec k σ y p s).1
  have hv := (decoderBox_spec k σ y p t).2.1
  have d := (Rat.cast_lt (K := ℝ)).mpr (hpq t s (fun i _ => hb i) (fun i _ => ha i))
  rw [Rat.cast_sub] at d
  have hdiff := lt_of_le_of_lt (sub_le_sub hv hu) d
  rw [neg_sub_neg] at hdiff
  exact (not_lt.mpr hdiff.le) (hN p hp)

/-- When all passing decoder intervals cluster at each rational observation, the
first and second control laws of any two optimal pairs coincide almost everywhere
under the source law and Lebesgue measure respectively. -/
theorem unique_of_decoderCollapse {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (h : decoderCollapse k σ) {a b c d : ℝ → ℝ}
    (ha : controlAdmissible σ a b) (hc : controlAdmissible σ c d)
    (hab : controlCost k σ a b = controlMinCost k σ)
    (hcd : controlCost k σ c d = controlMinCost k σ) :
    (∀ᵐ u ∂stdGauss, a ((σ:ℝ)*u) = c ((σ:ℝ)*u)) ∧ b =ᵐ[volume] d := by
  obtain ⟨s,hsa,hfa,hga⟩ := (all_solutions k σ hk hs ha).mp hab
  obtain ⟨t,hsc,hfc,hgc⟩ := (all_solutions k σ hk hs hc).mp hcd
  have he : g_c (BParam σ) (HParam σ) (stringToCode s) =
      g_c (BParam σ) (HParam σ) (stringToCode t) := by
    apply Rat.denseRange_cast.equalizer
      (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s))
      (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube t))
    exact funext fun y => le_antisymm (decoder_le hk hs h hsa hsc y)
      (decoder_le hk hs h hsc hsa y)
  have hf : f_min k (BParam σ) (HParam σ) (stringToCode s) =
      f_min k (BParam σ) (HParam σ) (stringToCode t) := by
    unfold f_min Q_c R_c
    rw [he]
  constructor
  · filter_upwards [hfa,hfc] with u hu hv
    rw [hf] at hu
    exact add_left_cancel (hu.trans hv.symm)
  · filter_upwards [hga,hgc] with y hu hv
    rw [he] at hu
    exact neg_injective (hu.trans hv.symm)

end Witsenhausen.Numeric
