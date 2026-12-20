module
public import Witsenhausen.NamedRecovery
@[expose] public section

/-! A test for essential uniqueness using the decoder search for named parameters. -/
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

variable {k σ : ℝ} {f g : ℚ → ℚ}

/-- Agreement of all continuous optimal decoders on the rationals also determines
the first control up to source-null sets. -/
theorem unique_of_agreement (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (h : ∀ a b c d v w : ℝ → ℝ, controlAdmissible σ a b → controlAdmissible σ c d →
      controlCost k σ a b = controlMinCost k σ → controlCost k σ c d = controlMinCost k σ →
      Continuous v → Continuous w → b =ᵐ[volume] v → d =ᵐ[volume] w →
      ∀ y : ℚ, v y = w y) : Unique k σ := by
  intro a b c d ha hc hab hcd
  obtain ⟨s,_,hsa⟩ := (optimal_iff_path hk hs hf hg ha).mp hab
  obtain ⟨t,_,htc⟩ := (optimal_iff_path hk hs hf hg hc).mp hcd
  obtain ⟨hfa,hga⟩ := hsa 0
  obtain ⟨hfc,hgc⟩ := htc 0
  let τ : ℝ := axis f g g 0
  let v := fun y => -g_c (BParam τ) (HParam τ) (stringToCode s) y
  let w := fun y => -g_c (BParam τ) (HParam τ) (stringToCode t) y
  have hv : Continuous v := (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg
  have hw : Continuous w := (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube t)).neg
  have hb : b =ᵐ[volume] v := by
    filter_upwards [hga] with y hy
    exact (neg_neg _).symm.trans (congrArg Neg.neg hy)
  have hd : d =ᵐ[volume] w := by
    filter_upwards [hgc] with y hy
    exact (neg_neg _).symm.trans (congrArg Neg.neg hy)
  have e : v = w := Rat.denseRange_cast.equalizer hv hw
    (funext (h a b c d v w ha hc hab hcd hv hw hb hd))
  have he : g_c (BParam τ) (HParam τ) (stringToCode s) =
      g_c (BParam τ) (HParam τ) (stringToCode t) :=
    funext fun y => neg_injective (congrFun e y)
  have hmin : f_min k (BParam τ) (HParam τ) (stringToCode s) =
      f_min k (BParam τ) (HParam τ) (stringToCode t) := by
    unfold f_min Q_c R_c
    rw [he]
  constructor
  · filter_upwards [hfa,hfc] with u hu hu'
    rw [hmin] at hu
    exact add_left_cancel (hu.trans hu'.symm)
  · rw [e] at hb
    exact hb.trans hd.symm

/-- Nonuniqueness produces one fixed rational observation and a positive rational
threshold below which every probe fails, regardless of its finite stage. -/
theorem gap_of_nonunique (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hn : ¬ Unique k σ) :
    ∃ y δ : ℚ, 0 < δ ∧ ∀ ε : ℚ, ε ≤ δ → ∀ n, probe f g y ε n = none := by
  by_contra! h
  apply hn
  apply unique_of_agreement hk hs hf hg
  intro a b c d v w ha hc hab hcd hv hw hb hd y
  by_contra hne
  obtain ⟨δ,hδ,hgap⟩ := exists_rat_btwn (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  obtain ⟨ε,he,n,hnone⟩ := h y δ (by exact_mod_cast hδ)
  cases hq : probe f g y ε n with
  | none => exact hnone hq
  | some q =>
    obtain ⟨v',hv',hb',hvq⟩ := attempt_sound hk hs hf hg hq ha hab
    obtain ⟨w',hw',hd',hwq⟩ := attempt_sound hk hs hf hg hq hc hcd
    rw [Measure.eq_of_ae_eq (hb'.symm.trans hb) hv' hv] at hvq
    rw [Measure.eq_of_ae_eq (hd'.symm.trans hd) hw' hw] at hwq
    have hε := (Rat.cast_le (K := ℝ)).mpr he
    rw [abs_sub_comm] at hvq
    linarith only [hgap,hε,hvq,hwq,abs_sub_le (v y) (q:ℝ) (w y)]

/-- The decoder search succeeds for every rational observation and positive
rational tolerance exactly when the optimal pair is essentially unique. -/
theorem unique_iff_probes (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) :
    Unique k σ ↔ ∀ y ε : ℚ, 0 < ε → ∃ n, (probe f g y ε n).isSome = true := by
  refine ⟨succeeds hk hs hf hg,?_⟩
  intro h
  by_contra hn
  obtain ⟨y,δ,hδ,hfail⟩ := gap_of_nonunique hk hs hf hg hn
  obtain ⟨n,hn⟩ := h y δ hδ
  rw [hfail δ le_rfl n] at hn
  contradiction

end Witsenhausen.Numeric.Named
