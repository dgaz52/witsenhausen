module

public import Witsenhausen.PathEstimates
public import Witsenhausen.PosteriorSlope

@[expose] public section

/-!
# Pathwise certificates for the finite policy list

A single bit stream selects a policy at every precision for an arbitrary
optimal pair. The bound controls the original actions on coupled runs,
even at measurable versions that differ on null sets.
-/

open MeasureTheory
namespace Witsenhausen.Numeric
open RationalTables FiniteRule

noncomputable def pathBudget (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) : ℝ :=
  @jointBound (chosenFamily k σ hk hs) k σ p

theorem path_estimate {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {s : ℕ → Bool} (hv : ∀ p, passes (adaptiveStage k σ) p s = true)
    {p : ℕ} (hp : 1 ≤ p) :
    let A := pathPolicy k σ p s
    jointError σ (A.first σ) A.second
      (fun x => f_min k (BParam σ) (HParam σ) (stringToCode s) x - x)
      (fun y => -g_c (BParam σ) (HParam σ) (stringToCode s) y) ≤ pathBudget k σ hk hs p := by
  intro A
  let _ : Family := chosenFamily k σ hk hs
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  have h := (solve_correct k σ hk hs).2.2.2.2.2 s |>.mpr hv
  rw [controlMinCost_eq_JStar] at h
  have ht := (Witsenhausen.stageTest_optimal_iff hk' hs' s).mp h
  unfold A
  rw [path_eq k σ hk hs]
  exact joint_path_estimate hk' hs' hp s
    (fun _ _ hx hy => passing_decoder_lipschitz hk' hs' ht hx hy)

theorem certified_path {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ s : ℕ → Bool, (∀ i, passes (adaptiveStage k σ) i s = true) ∧
      ∀ p : ℕ, 1 ≤ p →
        let A := pathPolicy k σ p s
        A ∈ policyList k σ p ∧
        jointError σ (A.first σ) A.second a b ≤ pathBudget k σ hk hs p := by
  obtain ⟨s,hv,hf,hg⟩ := (all_solutions k σ hk hs ha).mp ho
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  let g := g_c (BParam σ) (HParam σ) (stringToCode s)
  have hm : Measurable g := (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).measurable
  have hb : b =ᵐ[volume] fun y => -g y := by
    filter_upwards [hg] with y hy
    simpa only [neg_neg] using congrArg Neg.neg hy
  have hd := (observation_ae_iff (f := fun x => x + a x)
    (measurable_id.add ha.1) ha.2.1 hm.neg σ).mpr hb
  have he : ∀ᵐ q ∂stdGaussProd, (σ:ℝ)*q.1 + a (σ*q.1) = f (σ*q.1) :=
    Measure.quasiMeasurePreserving_fst.ae hf
  refine ⟨s,hv,?_⟩
  intro p hp A
  refine ⟨(mem_policyList k σ p A).mpr ⟨s,fun i _ => hv i,rfl⟩,?_⟩
  apply le_trans _ (path_estimate hk hs hv hp)
  apply le_of_eq
  unfold jointError
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf] with u hu
    rw [← hu]
    ring
  · apply integral_congr_ae
    filter_upwards [he,hd] with q hq hobs
    rw [hobs,hq,add_sub_cancel]
    rfl

end Witsenhausen.Numeric
