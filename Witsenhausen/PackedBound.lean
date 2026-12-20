module
public import Witsenhausen.IndexedMoments
@[expose] public section

open MeasureTheory Set
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open Ladder
open Effort (endpoint S)

theorem coeff_bound (i j : ℕ) (hi : i < 7) (hj : j < 5) :
    |Ladder.residualCoeff i j| ≤ (2:ℤ)^160 := by
  interval_cases i <;> interval_cases j <;> decide +kernel

private theorem endpoints (i : ℕ) (hi : i < 7) :
    (endpoint i:ℝ) ≤ endpoint (i+1) ∧ (endpoint (i+1):ℝ) ≤ 400000000 := by
  interval_cases i <;> norm_num [endpoint]

private theorem kernel_bound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 400000000) :
    |kernel dS x| ≤ 3^32 := by
  have hq : x^2/(2*(dS:ℝ)) ≤ 32 := by
    have hh := pow_le_pow_left₀ hx hu 2
    norm_num [dS,S]
    linarith
  have he : Real.exp 32 ≤ 3^32 := by
    rw [show (32:ℝ) = (32:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  unfold kernel expSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (Finset.sum_le_sum fun n _ => ?_)
    ((Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 32) 201).trans he)
  rw [abs_div,abs_pow,abs_neg,abs_of_nonneg
    (by unfold dS S; positivity : (0:ℝ) ≤ x^2/(2*(dS:ℝ))),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by unfold dS S; positivity) hq n) (by positivity)

private theorem weighted_bound (i k : ℕ) (hi : i < 7) (hk : k ≤ 244) :
    |weighted i 0 k| ≤ 3^32 * (400000000:ℝ)^244 * 400000000 := by
  obtain ⟨hl,hu⟩ := endpoints i hi
  rw [weighted,intervalIntegral.integral_of_le hl,← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const
    (C := 3^32 * (400000000:ℝ)^244) measure_Ioc_lt_top ?_)
  · rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hl)]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by positivity : (0:ℝ) ≤ endpoint i)).trans hu) (by positivity)
  · intro x hx
    have hx' : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1.le
    have hu' := hx.2.trans hu
    rw [Real.norm_eq_abs,pow_zero,mul_one,abs_mul,abs_pow,abs_of_nonneg hx']
    exact mul_le_mul (kernel_bound x hx' hu')
      ((pow_le_pow_left₀ hx' hu' k).trans (pow_le_pow_right₀ (by norm_num) hk))
      (by positivity) (by positivity)

set_option maxRecDepth 4000 in
private theorem size_check :
    3^32 * (400000000:ℕ)^244 * 400000000 * den dS 200 ≤ 2^25000 := by decide +kernel

theorem raw_bound (i k : ℕ) (hi : i < 7) (hk : k ≤ 244) :
    |Ladder.raw i k| ≤ (2:ℤ)^25000 := by
  have hd : 0 < (den dS 200:ℝ) := by
    exact_mod_cast den_pos dS 200 (by unfold dS S; positivity)
  have hb := weighted_bound i k hi hk
  rw [weighted_zero i k hk, abs_div,abs_of_pos hd,div_le_iff₀ hd] at hb
  have h := (Nat.cast_le (α := ℝ)).mpr size_check
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs,Int.cast_pow,Int.cast_ofNat]
  exact hb.trans h

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
