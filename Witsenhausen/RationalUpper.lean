module
public import Witsenhausen.CertificatePolynomials
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

namespace RationalIntegration

/-! An exact rational expression bounding the benchmark optimal cost. -/

private theorem split_cells (H : ℝ → ℝ) (w : ℕ → ℚ) (hn : ∀ x, 0 ≤ H x)
    (h : ∀ i < 14, (∫ x in Ioo (edge i:ℝ) (edge (i+1)), H x) ≤ (w i:ℝ)) :
    (∫ x in Icc (-40:ℝ) 40, H x) ≤ ((∑ i ∈ Finset.range 14, w i : ℚ):ℝ) := by
  rw [Rat.cast_sum]
  by_cases hi : IntegrableOn H (Icc (-40:ℝ) 40)
  · have hbound (i : ℕ) (hi : i ≤ 14) : (edge i:ℝ) ∈ Icc (-40:ℝ) 40 := by
      interval_cases i <;> norm_num [edge,data]
    have ht (i : ℕ) (hi' : i < 14) :
        IntervalIntegrable H volume (edge i:ℝ) (edge (i+1)) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (edge_le i hi')]
      exact hi.mono_set (Icc_subset_Icc (hbound i hi'.le).1 (hbound (i+1) hi').2)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by norm_num : (-40:ℝ) ≤ 40)]
    have he := intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (edge i:ℝ)) ht
    rw [edge_start,edge_end] at he
    push_cast at he
    rw [← he]
    refine Finset.sum_le_sum fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    rw [intervalIntegral.integral_of_le (edge_le i hi''),integral_Ioc_eq_integral_Ioo]
    exact h i hi''
  · rw [integral_undef hi]
    exact Finset.sum_nonneg fun i hi' =>
      (integral_nonneg hn).trans (h i (Finset.mem_range.mp hi'))

noncomputable def firstCell (i : ℕ) : ℚ :=
  interval (firstPoly (F i)) (edge i) (edge (i+1))

noncomputable def secondCell (j : ℤ) (i : ℕ) : ℚ :=
  if |2*(j:ℚ)+1-center i| ≤ 160 then
    rectangle (secondPoly (F i) (G j)) (edge i) (edge (i+1)) (lower j) (upper j)
  else 0

noncomputable def firstTotal := ∑ i ∈ Finset.range 14, firstCell i
noncomputable def secondTotal := ∑ j ∈ binIndex, ∑ i ∈ Finset.range 14, secondCell j i

theorem firstTotal_upper : Decoder.firstIntegral ≤ (firstTotal:ℝ) := by
  unfold Decoder.firstIntegral firstTotal
  refine split_cells _ firstCell ?_ ?_
  · intro x
    unfold sourceDensity effort
    exact mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num)) (by positivity)
  · intro i hi
    exact first_upper _ _ (edge_le i hi) (F i) Encoder.state
      (fun x hx => (encoder_cell i hi x hx).1)

private theorem binTotal_upper (j : ℤ) (hj : j ∈ binIndex) :
    (∫ x in Icc (-40:ℝ) 40 ∩ matching Encoder.center j, sourceDensity x *
      ∫ y in observationBin j, gaussianPDFReal 0 1 (y-Encoder.state x) *
        (Encoder.state x-Decoder.raw y)^2) ≤
      ((∑ i ∈ Finset.range 14, secondCell j i : ℚ):ℝ) := by
  have hm : MeasurableSet (matching Encoder.center j) :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_const.sub Encoder.center_measurable)) measurable_const
  rw [← setIntegral_indicator hm]
  refine split_cells _ (secondCell j) ?_ ?_
  · intro x
    unfold Set.indicator
    split
    · exact mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num))
        (integral_nonneg fun y => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
    · exact le_rfl
  · intro i hi
    have he (x : ℝ) (hx : x ∈ Ioo (edge i:ℝ) (edge (i+1))) :
        x ∈ matching Encoder.center j ↔ |2*(j:ℚ)+1-center i| ≤ 160 := by
      change |binCenter j - Encoder.center x| ≤ 160 ↔ _
      rw [(encoder_cell i hi x hx).2, binCenter]
      exact_mod_cast Iff.rfl
    unfold secondCell
    split
    next h =>
      apply le_trans _ (second_upper _ _ _ _ (edge_le i hi) (bin_ordered j)
        (F i) (G j) Encoder.state Decoder.raw
        (fun x hx => (encoder_cell i hi x hx).1) (fun x _ y hy => decoder_cell j hj x y hy))
      apply le_of_eq
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Set.indicator_of_mem ((he x hx).mpr h), bin_edges, integral_Icc_eq_integral_Ioo]
    next h =>
      push_cast
      apply le_of_eq
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact Set.indicator_of_notMem (mt (he x hx).mp h) _

theorem secondTotal_upper : Decoder.secondIntegral ≤ (secondTotal:ℝ) := by
  unfold Decoder.secondIntegral secondTotal
  rw [Rat.cast_sum]
  exact Finset.sum_le_sum binTotal_upper

/-- This finite rational expression is an upper bound. Its evaluation
is separate from the validity of the bound. -/
noncomputable def total : ℚ := firstTotal + secondTotal + 4/10^12

theorem rational_upper : controlMinCost (1/25) 5 ≤ (total:ℝ) := by
  unfold total
  push_cast
  exact Decoder.compact_upper.trans
    (add_le_add (add_le_add firstTotal_upper secondTotal_upper) le_rfl)

end RationalIntegration
end UpperCertificate
end Witsenhausen

