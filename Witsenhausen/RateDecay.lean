module

public import Witsenhausen.PathEstimates
public import Witsenhausen.Growth
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Decay of the certified joint error bound

The executable cutoff schedule has squared observation radius growing at
most linearly. Multiplication by any fixed polynomial therefore preserves
the decay of the error terms inherited from the dyadic tolerance.
-/

open Filter Topology
namespace Witsenhausen
set_option linter.concreteInstances false

/-- Decay faster than every inverse power of the stage number. -/
def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, Tendsto (fun p : ℕ => (p:ℝ)^n * f p) atTop (𝓝 0)

namespace Rapid
variable {f g : ℕ → ℝ}

theorem add (h : Rapid f) (h' : Rapid g) : Rapid (fun p => f p + g p) := by
  intro n
  simpa only [mul_add,add_zero] using (h n).add (h' n)

theorem scale (h : Rapid f) (c : ℝ) : Rapid (fun p => c * f p) := by
  intro n
  simpa only [mul_left_comm c, mul_zero] using (h n).const_mul c

theorem div (h : Rapid f) (c : ℝ) : Rapid (fun p => f p / c) := by
  intro n
  simpa only [mul_div_assoc,zero_div] using (h n).div_const c

theorem sqrt (h : Rapid f) : Rapid (fun p => Real.sqrt (f p)) := by
  intro n
  have ht := (h (n*2)).sqrt
  simp only [pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) n),
    Real.sqrt_zero] at ht
  exact ht

theorem smaller (h : Rapid f) (hb : ∀ᶠ p in atTop, 0 ≤ g p ∧ g p ≤ f p) :
    Rapid g := by
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h n) ?_ ?_
  · filter_upwards [hb] with p hp
    exact mul_nonneg (by positivity) hp.1
  · filter_upwards [hb] with p hp
    exact mul_le_mul_of_nonneg_left hp.2 (by positivity)

theorem linear (h : Rapid f) (hf : ∀ p, 0 ≤ f p) (c : ℝ)
    (hb : ∀ᶠ p in atTop, 0 ≤ g p ∧ g p ≤ c*((p:ℝ)+1)) :
    Rapid (fun p => g p * f p) := by
  have ht : Rapid (fun p : ℕ => (p:ℝ) * f p) := by
    intro n
    simpa only [pow_succ,mul_assoc] using h (n+1)
  apply ((ht.add h).scale c).smaller
  filter_upwards [hb] with p hp
  refine ⟨mul_nonneg hp.1 (hf p), ?_⟩
  simpa only [mul_assoc,add_mul,one_mul] using mul_le_mul_of_nonneg_right hp.2 (hf p)

theorem eta : Rapid stageEta := by
  intro n
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one n
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 32
  simpa only [stageEta,two_zpow_neg_nat,mul_div_assoc,zero_div] using h

end Rapid

namespace Numeric

theorem chosen_stage_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    (@FiniteRule.stageS (chosenFamily k σ hk hs) k σ p + 1)^2 ≤
      spaceConstant k σ (ceilQ (2+2*σ)) * (p+1) := by
  unfold FiniteRule.stageS FiniteRule.stageT FiniteRule.stageR chosenFamily
  rw [FiniteRule.specialize_pick]
  exact space_growth k σ hk hs _ p

end Numeric
namespace FiniteRule

variable [Family]

theorem rapid_joint {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ) (C : ℝ)
    (hb : ∀ p : ℕ, (stageS k σ p:ℝ) ≤ C*((p:ℝ)+1)) :
    Rapid (jointBound k σ) := by
  let R := fun p => (stageR k σ p : ℝ)
  let T := fun p => (stageT k σ p : ℝ)
  let S := fun p => (stageS k σ p : ℝ)
  let H := fun p => Real.sqrt (stageEta p / k)
  let D := Real.sqrt (DParam σ / k)
  let A := fun p => max (T p) (2*(σ*R p + H p) + D)
  let E := fun p => Real.exp (-(R p)^2/4)
  let U := fun p => S p + 2*σ
  have hh : Rapid H := (Rapid.eta.div k).sqrt
  have he : Rapid E := by
    apply Rapid.eta.smaller
    refine Eventually.of_forall fun p => ⟨Real.exp_pos _ |>.le, ?_⟩
    have h := stageR_T_tail_lt_eta hk hs p
    have hd := DParam_pos σ
    apply le_trans _ h.le
    apply le_mul_of_one_le_left (Real.exp_pos _).le
    linarith [mul_nonneg hk.le (sq_nonneg σ),sq_nonneg (stageT k σ p : ℝ),
      sq_nonneg (BParam σ : ℝ)]
  have ha : ∀ᶠ p in atTop, 0 ≤ A p ∧ A p ≤ (C+2)*((p:ℝ)+1) := by
    have ht : Tendsto H atTop (𝓝 0) := by simpa using hh 0
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with p hp
    have ht' : T p ≤ S p := by simp [T,S,stageS]
    have hs' : S p ≤ C*((p:ℝ)+1) := hb p
    have hx : 2*σ*R p + D + 1 < T p := stageT_gt hk hs p
    refine ⟨le_max_of_le_left (Nat.cast_nonneg _), max_le ?_ ?_⟩ <;>
      linarith [Nat.cast_nonneg (α := ℝ) p]
  have hu : ∀ᶠ p in atTop, 0 ≤ U p ∧ U p ≤ (C+2*σ)*((p:ℝ)+1) := by
    refine Eventually.of_forall fun p => ?_
    unfold U S
    exact ⟨by positivity,by nlinarith [hb p,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) p)]⟩
  have hr : Rapid (rowBound k σ) := by
    have hah := hh.linear (fun p => Real.sqrt_nonneg _) (C+2) ha
    have ha' (p : ℕ) : 0 ≤ A p := le_max_of_le_left (Nat.cast_nonneg _)
    have h1 := ((hah.scale 4).div σ).add (hh.scale 4)
    have h2 := h1.linear (fun p => by have := ha' p; unfold H; positivity) (C+2) ha
    have h3 := (h2.scale 2).add (he.scale (24*σ^2+4*D^2))
    unfold rowBound
    simp only [mul_assoc] at h3 ⊢
    exact h3
  have hr0 (p : ℕ) : 0 ≤ rowBound k σ p := by
    unfold rowBound
    dsimp only
    positivity
  have hd : Rapid (fun p => (stageEta p / (2*(stageW k σ p:ℝ)))^2) := by
    apply Rapid.eta.smaller
    filter_upwards [tendsto_stageEta_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with p hp
    have hw : (1:ℝ) ≤ stageW k σ p := by exact_mod_cast stageW_pos k σ p
    have hv := stageEta_pos p
    have hd := div_le_self hv.le (by linarith : 1 ≤ 2*(stageW k σ p:ℝ))
    refine ⟨sq_nonneg _, (pow_le_pow_left₀ (by positivity) hd 2).trans ?_⟩
    nlinarith
  have hu0 (p) : 0 ≤ U p := by unfold U S; positivity
  have h1 := hr.linear hr0 _ hu
  have h2 := h1.linear (fun p => mul_nonneg (hu0 p) (hr0 p)) _ hu
  have h3 := h2.linear (fun p => by have := hu0 p; have := hr0 p; positivity) _ hu
  have h4 := h3.linear (fun p => by have := hu0 p; have := hr0 p; positivity) _ hu
  let K := 8*σ+4+(4*Real.sqrt ((DParam σ+4)/k)+2*(BParam σ:ℝ))
  have h := hr.add (((hd.scale 2).add (h4.scale 2)).add (he.scale (6*K^2)))
  unfold jointBound
  simp only [E,R,sq,mul_assoc] at h ⊢
  exact h

end FiniteRule

namespace Numeric

/-- The joint bound for the executable schedule vanishes even after
multiplication by any fixed nonnegative integral power of the stage. -/
theorem jointBound_decay (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (n : ℕ) :
    Tendsto (fun p : ℕ => (p:ℝ)^n *
      @FiniteRule.jointBound (chosenFamily k σ hk hs) k σ p) atTop (𝓝 0) := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  let C := spaceConstant k σ (ceilQ (2+2*σ))
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs' : (0:ℝ) < σ := by exact_mod_cast hs
  refine FiniteRule.rapid_joint hk' hs' C ?_ n
  intro p
  have h : (FiniteRule.stageS k σ p + 1)^2 ≤ C*(p+1) := chosen_stage_growth k σ hk hs p
  have hl : FiniteRule.stageS k σ p ≤ C*(p+1) := by nlinarith
  exact_mod_cast hl

theorem tendsto_jointBound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    Tendsto (@FiniteRule.jointBound (chosenFamily k σ hk hs) k σ) atTop (𝓝 0) := by
  simpa using jointBound_decay k σ hk hs 0

end Numeric
end Witsenhausen
