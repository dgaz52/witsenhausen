module
public import Witsenhausen.RowCertificate0
public import Witsenhausen.RowCertificate1
public import Witsenhausen.RowCertificate2
public import Witsenhausen.RowCertificate3
public import Witsenhausen.RowCertificate4
public import Witsenhausen.RowCertificate5
public import Witsenhausen.ConstantCheck
public import Witsenhausen.BenchmarkPolicy
public import Witsenhausen.BenchmarkTightening
public import Witsenhausen.BenchmarkRefinement
public import Witsenhausen.SmallBenchmark
@[expose] public section

namespace Witsenhausen.UpperCertificate
open RationalIntegration RationalIntegration.Dense RationalIntegration.Dense.IntegerMix
open RationalIntegration.Dense.Convolution

theorem all_parts (i : ℕ) (hi : i < 7) : checkPart i (goal i) = true := by
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact constant_check

theorem cost_sum : (13483541076556754018:ℝ)/10^20 + (remainder:ℝ) ≤
    0.16692231010542374877 := by
  have h : 13483541076556754018*100 + 2*Packed.sumZ goal 7 = (1669223101054237487700:ℤ) :=
    by decide +kernel
  rw [Packed.sumZ_eq] at h
  have h' := congrArg (fun z : ℤ => (z:ℝ)) h
  push_cast at h'
  have hp := Finset.sum_le_sum (s:=Finset.range 7)
    (fun i hi => part_le i (Finset.mem_range.mp hi) (goal i) (all_parts i (Finset.mem_range.mp hi)))
  rw [← Finset.sum_div] at hp
  unfold remainder
  push_cast
  norm_num at h' ⊢
  linarith only [hp,h']

theorem benchmark_upper : controlMinCost (1/25) 5 < 0.16692231010542374877 :=
  short_upper.trans_le cost_sum

theorem benchmark_interval :
    0.053125 ≤ controlMinCost (1/25) 5 ∧ controlMinCost (1/25) 5 < 0.166922310114 :=
  ⟨by linarith only [GaussianOverlap.benchmark_lower],by linarith only [benchmark_upper]⟩

theorem benchmark_policy_cost :
    controlCost (1/25) 5 benchmarkFirst benchmarkSecond < 0.16692231010363374877 := by
  apply lt_of_lt_of_le _ (show (13483541076556754018:ℝ)/10^20 + (remainder:ℝ) - 179/10^14 ≤
      0.16692231010363374877 by linarith only [cost_sum])
  apply benchmark_policy_bound.trans_lt
  have h (i : ℕ) (hi : i ∈ Finset.range 7) :
      (secondCost (7+i):ℝ) ≤ shortCost (7+i) + (1/10^18:ℝ) := by
    rw [Finset.mem_range] at hi
    linarith [(abs_le.mp (shortCost_error (7+i) (by omega))).2]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have he := (Rat.cast_lt (K := ℝ)).mpr Effort.effort_bound
  unfold halfBound positiveCost remainder
  rw [Finset.sum_add_distrib]
  push_cast at hs he ⊢
  linarith only [hs,he]

theorem benchmark_upper_refined :
    controlMinCost (1/25) 5 < 0.16692231010363374877 := by
  apply lt_of_le_of_lt _ benchmark_policy_cost
  rw [controlMinCost_eq_JStar, controlCost_eq_witsCost]
  exact JStar_le_witsCost (by norm_num) ((controlAdmissible_iff _ _ _).mp benchmark_admissible)

theorem benchmark_gap (a c : ℝ) :
    controlCost (1/25) 5 benchmarkFirst benchmarkSecond + 0.79307768989457625123 <
      witsCost (1/25) 5 (fun x => a*x) (fun y => c*y) := by
  have h := (Lattice.linear_optimum (show (2:ℝ) ≤ 5 by norm_num)).2
    (show witsCost (1/(5:ℝ)^2) 5 (fun x => a*x) (fun y => c*y) ∈ _ from ⟨a,c,rfl⟩)
  norm_num at h
  linarith only [h,benchmark_policy_cost]

theorem sharp_of_check {limit : ℕ}
    (h : ChainCertificate.Rational.Fixed.Small.check limit = true) :
    0.1561947 < controlMinCost (1/25) 5 ∧ controlMinCost (1/25) 5 < 0.166922310114 :=
  ⟨ChainCertificate.Rational.Fixed.Small.check_sound h,benchmark_interval.2⟩

end Witsenhausen.UpperCertificate
