module

public import Witsenhausen.PolicyRecovery

@[expose] public section

/-!
# Reflection and odd representatives of optimal controls

Reflection preserves the independent Gaussian pair and the two squared losses.
Essential uniqueness therefore forces essential oddness. An odd representative
can be chosen everywhere while preserving monotonicity of the first state and
continuity of the second control. No uniqueness assumption is needed for the
reflection identities themselves.
-/

open MeasureTheory ProbabilityTheory Filter
namespace Witsenhausen

def reflectedControl (u : ℝ → ℝ) (x : ℝ) := -u (-x)

private theorem gauss_reflect : MeasurePreserving (fun x : ℝ => -x) stdGauss stdGauss :=
  ⟨measurable_neg, by rw [stdGauss, gaussianReal_map_neg, neg_zero]⟩

private theorem pair_reflect :
    MeasurePreserving (⇑((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)))
      stdGaussProd stdGaussProd :=
  gauss_reflect.prod gauss_reflect

private theorem effort_reflect (σ : ℝ) (a : ℝ → ℝ) (u : ℝ) :
    (reflectedControl a (σ*u))^2 = (a (σ*(-u)))^2 := by
  rw [reflectedControl, mul_neg, neg_sq]

private theorem loss_reflect (σ : ℝ) (a b : ℝ → ℝ) (u v : ℝ) :
    (σ*u + reflectedControl a (σ*u) +
      reflectedControl b (σ*u + reflectedControl a (σ*u) + v))^2 =
    (σ*(-u) + a (σ*(-u)) + b (σ*(-u) + a (σ*(-u)) + -v))^2 := by
  unfold reflectedControl
  rw [mul_neg, show -(σ*u + -a (-(σ*u)) + v) = -(σ*u) + a (-(σ*u)) + -v by ring]
  ring

theorem reflected_admissible {σ : ℝ} {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) :
    controlAdmissible σ (reflectedControl a) (reflectedControl b) := by
  obtain ⟨hm,hn,h₁,h₂⟩ := ha
  refine ⟨(hm.comp measurable_neg).neg, (hn.comp measurable_neg).neg, ?_, ?_⟩
  · exact ((gauss_reflect.integrable_comp h₁.aestronglyMeasurable).mpr h₁).congr
      (Eventually.of_forall fun u => (effort_reflect σ a u).symm)
  · exact ((pair_reflect.integrable_comp h₂.aestronglyMeasurable).mpr h₂).congr
      (Eventually.of_forall fun p => (loss_reflect σ a b p.1 p.2).symm)

theorem reflected_cost (k σ : ℝ) (a b : ℝ → ℝ) :
    controlCost k σ (reflectedControl a) (reflectedControl b) = controlCost k σ a b := by
  unfold controlCost
  rw [← pair_reflect.integral_comp' (fun p : ℝ × ℝ =>
    k * (a (σ * p.1)) ^ 2 + (σ * p.1 + a (σ * p.1) + b (σ * p.1 + a (σ * p.1) + p.2)) ^ 2)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only
  rw [effort_reflect, loss_reflect]
  rfl

/-- Essential uniqueness makes every optimal pair odd up to the relevant null sets. -/
theorem essential_odd_of_unique {k σ : ℝ}
    (hu : ∀ a b c d, controlAdmissible σ a b → controlAdmissible σ c d →
      controlCost k σ a b = controlMinCost k σ → controlCost k σ c d = controlMinCost k σ →
      (∀ᵐ u ∂stdGauss, a (σ*u) = c (σ*u)) ∧ b =ᵐ[volume] d)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    (∀ᵐ u ∂stdGauss, a (σ*u) = -a (-(σ*u))) ∧ (∀ᵐ y ∂volume, b y = -b (-y)) :=
  hu a b _ _ ha (reflected_admissible ha) ho ((reflected_cost k σ a b).trans ho)


/-- Under essential uniqueness there is a globally optimal pair with everywhere
odd controls, monotone first state and continuous second control. The hypotheses
allow arbitrary positive real parameters. -/
theorem odd_representative_of_unique {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    (hu : ∀ a b c d, controlAdmissible σ a b → controlAdmissible σ c d →
      controlCost k σ a b = controlMinCost k σ → controlCost k σ c d = controlMinCost k σ →
      (∀ᵐ u ∂stdGauss, a (σ*u) = c (σ*u)) ∧ b =ᵐ[volume] d) :
    ∃ a b : ℝ → ℝ, controlAdmissible σ a b ∧ controlCost k σ a b = controlMinCost k σ ∧
      (∀ x, a (-x) = -a x) ∧ (∀ y, b (-y) = -b y) ∧
      Monotone (fun x => x + a x) ∧ Continuous b := by
  obtain ⟨s,hpass⟩ := exists_passing_all_stageTest hk hs
  have hcode := stringToCode_mem_codeCube s
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  let g := g_c (BParam σ) (HParam σ) (stringToCode s)
  have hf : Monotone f := f_min_mono hk (BParam_nonneg σ) _ hcode
  have hg : Continuous g := continuous_g_c_in_y _ _ hcode
  have had : Admissible σ f g := admissible_f_min_g_c hk (BParam_nonneg σ) _ σ hcode
  let b := fun y => -g y
  have hb : Continuous b := hg.neg
  have hneg : (fun y => -b y) = g := funext fun _ => neg_neg _
  have hstate (F : ℝ → ℝ) : (fun x => x + (F x - x)) = F := by funext; ring
  have hctl : controlAdmissible σ (fun x => f x - x) b := by
    rw [controlAdmissible_iff, hneg, hstate]
    exact had
  have hopt : controlCost k σ (fun x => f x - x) b = controlMinCost k σ := by
    rw [controlCost_eq_witsCost, controlMinCost_eq_JStar, hneg, hstate]
    exact (all_optimal_pairs hk hs had).mpr
      ⟨s,hpass,Eventually.of_forall fun _ => rfl, EventuallyEq.rfl⟩
  obtain ⟨hao,hbo⟩ := essential_odd_of_unique hu hctl hopt
  have hbe : b = reflectedControl b :=
    Measure.eq_of_ae_eq hbo hb (hb.comp continuous_neg).neg
  let F := fun x => (f x - f (-x)) / 2
  have hmono : Monotone F := by
    intro x y hxy
    exact div_le_div_of_nonneg_right (sub_le_sub (hf hxy) (hf (neg_le_neg hxy))) (by norm_num)
  have he : ∀ᵐ u ∂stdGauss, F (σ*u) = f (σ*u) := by
    filter_upwards [hao] with u h
    unfold F
    linarith
  have had' : Admissible σ F g := by
    refine ⟨hmono.measurable,hg.measurable,had.2.2.1.congr ?_,had.2.2.2.congr ?_⟩
    · filter_upwards [he] with u h
      rw [h]
    · have hfst : ∀ᵐ p ∂stdGaussProd, F (σ*p.1) = f (σ*p.1) :=
        Measure.quasiMeasurePreserving_fst.ae he
      filter_upwards [hfst] with p h
      rw [h]
  refine ⟨fun x => F x - x, b, ?_, ?_, ?_, ?_, ?_, hb⟩
  · rw [controlAdmissible_iff, hneg, hstate]
    exact had'
  · rw [controlCost_eq_witsCost, controlMinCost_eq_JStar, hneg, hstate]
    exact (all_optimal_pairs hk hs had').mpr ⟨s,hpass,he,EventuallyEq.rfl⟩
  · intro x
    simp only [F, neg_neg]
    ring
  · intro y
    simpa only [reflectedControl,neg_neg] using congrFun hbe (-y)
  · rw [hstate]
    exact hmono

end Witsenhausen
