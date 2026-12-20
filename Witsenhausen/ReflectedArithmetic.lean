module
public import Witsenhausen.MomentArithmetic
@[expose] public section

open MeasureTheory Polynomial
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense

/-! Reflection pairs the seven negative encoder cells with their
positive counterparts and reverses the order of the 800 decoder bins. -/

private theorem reflection_edges (i : ℕ) (hi : i < 7) :
    edge (6-i) = -edge (7+i+1) ∧ edge (6-i+1) = -edge (7+i) ∧
      center (6-i) = -center (7+i) := by
  interval_cases i <;> norm_num [edge,center,which,data]

private theorem reflection_F (i : ℕ) (hi : i < 7) (x : ℝ) :
    ev (-x) (F (6-i)) = -ev x (F (7+i)) := by
  have hl : 6-i < 7 := by omega
  have hr : ¬7+i < 7 := by omega
  have he : which (6-i) = which (7+i) := by
    unfold which
    rw [ite_eq_left hl,ite_eq_right hr]
    omega
  unfold F
  rw [ite_eq_left hl,ite_eq_right hr,he,map_neg,Row.eval_poly,Row.eval_poly,map_neg,ev_X,ev_X,neg_neg]

private theorem reflection_source (x : ℝ) :
    ev (-x) sourcePoly = ev x sourcePoly := by
  rw [sourcePoly_eval,sourcePoly_eval,neg_div]
  unfold normalMajor
  rw [neg_sq]

theorem first_reflection (i : ℕ) (hi : i < 7) :
    firstCost (6-i) = firstCost (7+i) := by
  rw [← firstCell_eq,← firstCell_eq]
  apply Rat.cast_injective (α := ℝ)
  obtain ⟨hl,hr,_⟩ := reflection_edges i hi
  unfold firstCell
  rw [interval_eq,interval_eq,hl,hr,Rat.cast_neg,Rat.cast_neg,
    ← intervalIntegral.integral_comp_neg]
  have he (x : ℝ) : ev (-x) (firstPoly (F (6-i))) = ev x (firstPoly (F (7+i))) := by
    rw [firstPoly_eval,firstPoly_eval,reflection_source,reflection_F i hi]
    ring
  simp_rw [he]

private lemma pos_decoder (j : ℤ) (hj : 0 ≤ j) (y : ℝ) :
    ev (-y) (decoderPoly (-j-1)) = -ev y (decoderPoly j) := by
  unfold decoderPoly
  rw [ite_eq_right (by omega : ¬ 0 ≤ -j-1),ite_eq_left hj,show -(-j-1)-1=j by ring,map_neg]
  have he : ev (-y) (C (2*((-j-1:ℤ):ℚ)+1)-16*X) =
      ev y (16*X-C (2*(j:ℚ)+1)) := by
    simp [map_ofNat]; ring
  simp only [map_add,map_mul] at he
  unfold uniCubic
  simp only [map_add,map_mul,map_pow,ev_C,he]

private theorem reflection_G (j : ℤ) (x y : ℝ) :
    ev₂ (-x) (-y) (G (-j-1)) = -ev₂ x y (G j) := by
  rw [decoderPoly_eval,decoderPoly_eval]
  by_cases hj : 0 ≤ j
  · exact pos_decoder j hj y
  · have h := pos_decoder (-j-1) (by omega) (-y)
    rw [show -(-j-1)-1=j by ring,neg_neg] at h
    exact (neg_eq_iff_eq_neg.mp h.symm)


theorem rectangle_reflection (i : ℕ) (hi : i < 7) (j : ℤ) :
    secondCell (-j-1) (6-i) = secondCell j (7+i) := by
  obtain ⟨hl,hr,hc⟩ := reflection_edges i hi
  unfold secondCell
  rw [hc,show 2*((-j-1:ℤ):ℚ)+1 - -center (7+i) = -(2*(j:ℚ)+1-center (7+i)) by
    push_cast; ring, abs_neg]
  split
  · apply Rat.cast_injective (α := ℝ)
    have h₁ : lower (-j-1) = -upper j := by unfold lower upper; push_cast; ring
    have h₂ : upper (-j-1) = -lower j := by unfold lower upper; push_cast; ring
    rw [rectangle_eq,rectangle_eq,hl,hr,h₁,h₂]
    simp only [Rat.cast_neg]
    have he (x y : ℝ) :
        ev₂ (-x) (-y) (secondPoly (F (6-i)) (G (-j-1))) =
        ev₂ x y (secondPoly (F (7+i)) (G j)) := by
      rw [secondPoly_eval,secondPoly_eval,reflection_source,reflection_F i hi,reflection_G]
      rw [show -y - -ev x (F (7+i)) = -(y-ev x (F (7+i))) by ring]
      unfold normalMajor
      rw [neg_sq]
      ring
    simp_rw [← intervalIntegral.integral_comp_neg,he]
  · rfl

private theorem cost_bins (i : ℕ) : secondCost i = ∑ j ∈ binIndex, secondCell j i := by
  rw [← secondCost_eq]
  unfold decoderMoment
  rw [← mix_sum (selectedBins i) (encoderMoment i) (binMoment i)]
  unfold selectedBins
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by rw [secondCell,rectangle_mix]

theorem second_reflection (i : ℕ) (hi : i < 7) :
    secondCost (6-i) = secondCost (7+i) := by
  rw [cost_bins,cost_bins]
  have hb (j : ℤ) (hj : j ∈ binIndex) : -j-1 ∈ binIndex := by
    simp only [binIndex,Finset.mem_Icc] at *
    omega
  symm
  refine Finset.sum_bij' (fun j _ => -j-1) (fun j _ => -j-1) hb hb
    (fun _ _ => by ring) (fun _ _ => by ring) ?_
  exact fun j _ => (rectangle_reflection i hi j).symm

def positiveCost (i : ℕ) := firstCost (7+i) + secondCost (7+i)

def halfBound := 2 * (∑ i ∈ Finset.range 7, positiveCost i) + 4/10^12

theorem bound_reflected : bound = halfBound := by
  unfold bound halfBound
  rw [show 14 = (7:ℕ)+7 by rfl,Finset.sum_range_add, two_mul]
  have hs : (∑ i ∈ Finset.range 7, (firstCost i + secondCost i)) =
      ∑ i ∈ Finset.range 7, positiveCost i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    change firstCost (6-i) + secondCost (6-i) = _
    rw [first_reflection i hi',second_reflection i hi']
    rfl
  rw [hs]
  rfl

theorem reflected_upper : controlMinCost (1/25) 5 ≤ (halfBound:ℝ) :=
  bound_reflected ▸ arithmetic_upper

end Witsenhausen.UpperCertificate.RationalIntegration.Dense
