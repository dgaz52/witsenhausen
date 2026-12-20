module
public import Witsenhausen.BenchmarkDecoder
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

/-! A single even Taylor polynomial gives a global upper bound for both
Gaussian densities. This avoids a floating point remainder estimate. -/

noncomputable def expSum (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (-x)^i / (i.factorial:ℝ)

private lemma term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (-z)^(n+1) / ((n+1).factorial:ℝ))
      (-((-x)^n / (n.factorial:ℝ))) x := by
  have h : HasDerivAt (fun z : ℝ => -z) (-1) x := (hasDerivAt_id' x).neg
  convert (h.pow (n+1)).div_const ((n+1).factorial:ℝ) using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel]
  field_simp

private lemma sum_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (expSum (n+1)) (-(expSum n x)) x := by
  have h := HasDerivAt.fun_sum (u := Finset.range (n+1))
    (A := fun i z => (-z)^(i+1) / ((i+1).factorial:ℝ))
    (A' := fun i => -((-x)^i/(i.factorial:ℝ))) (fun i _ => term_deriv i x)
  rw [Finset.sum_neg_distrib] at h
  have he : expSum (n+1) = fun z => (∑ i ∈ Finset.range (n+1),
      (-z)^(i+1) / ((i+1).factorial:ℝ)) + 1 := by
    funext z
    unfold expSum
    rw [Finset.sum_range_succ']
    simp
  rw [he]
  exact h.add_const 1

private lemma product_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => exp z * expSum (n+1) z)
      (exp x * ((-x)^(n+1)/((n+1).factorial:ℝ))) x := by
  convert (hasDerivAt_exp x).mul (sum_deriv n x) using 1
  unfold expSum
  rw [Finset.sum_range_succ]
  ring

private lemma expSum_zero (n : ℕ) : expSum n 0 = 1 := by
  unfold expSum
  rw [Finset.sum_range_succ']
  simp

theorem expSum_upper {n : ℕ} (hn : Even (n+1)) {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ expSum (n+1) x := by
  have hd : Differentiable ℝ (fun z => exp z * expSum (n+1) z) :=
    fun z => (product_deriv n z).differentiableAt
  have hm := monotone_of_deriv_nonneg hd (fun z => by
    rw [(product_deriv n z).deriv]
    exact mul_nonneg (exp_pos _).le (div_nonneg (hn.pow_nonneg _) (by positivity)))
  have h := hm hx
  dsimp only at h
  rw [expSum_zero, exp_zero, one_mul] at h
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _), mul_comm]
  exact h

theorem expSum_error {n : ℕ} (hn : Even n) {x : ℝ} (hx : 0 ≤ x) :
    expSum n x - exp (-x) ≤ x^(n+1) / ((n+1).factorial:ℝ) := by
  have hd : Differentiable ℝ (fun z => exp z * expSum (n+1) z) :=
    fun z => (product_deriv n z).differentiableAt
  have hm := antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) hd.continuous.continuousOn
    hd.differentiableOn (fun z hz => by
      have hz' : 0 ≤ z := interior_subset hz
      rw [(product_deriv n z).deriv,pow_succ,hn.neg_pow]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg hz' _) (neg_nonpos.mpr hz')) (by positivity)))
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at h
  rw [expSum_zero,exp_zero,one_mul] at h
  have he : expSum (n+1) x ≤ exp (-x) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
    exact h
  unfold expSum at he ⊢
  rw [Finset.sum_range_succ, pow_succ, hn.neg_pow,mul_neg, neg_div] at he
  rw [pow_succ]
  linarith only [he]

noncomputable def normalMajor (v : ℝ) := 0.398942280401433 * expSum 200 (v^2/2)

theorem density_upper (v : ℝ) : gaussianPDFReal 0 1 v ≤ normalMajor v := by
  have hp : (√(2*π))⁻¹ ≤ 0.398942280401433 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hs : 2.506628274631 ≤ √(2*π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [pi_gt_d20]
    linarith
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,neg_div,normalMajor]
  exact mul_le_mul hp (expSum_upper (n := 199) ⟨100,rfl⟩ (by positivity))
    (exp_pos _).le (by norm_num)

theorem density_major_nonneg (v : ℝ) : 0 ≤ normalMajor v :=
  (gaussianPDFReal_nonneg _ _ _).trans (density_upper v)

theorem normalMajor_continuous : Continuous normalMajor := by
  unfold normalMajor expSum
  fun_prop

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
theorem truncation_error {v : ℝ} (hv : |v| ≤ 41/4) :
    expSum 200 (v^2/2) - exp (-(v^2/2)) ≤ 1/10^31 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hsq
  have h : v^2/2 ≤ 52.54 := by linarith
  apply le_trans (expSum_error (n := 200) ⟨100,rfl⟩ (by positivity))
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _)
    (by positivity)).trans ?_
  norm_num [Nat.factorial]

theorem density_precision {v : ℝ} (hv : |v| ≤ 41/4) :
    normalMajor v - gaussianPDFReal 0 1 v ≤ 1/10^15 := by
  have hp : 0.3989422804014325 ≤ (√(2*π))⁻¹ := by
    rw [← one_div (√(2*π)), le_div_iff₀ (by positivity)]
    have hs : √(2*π) ≤ 2.506628274631001 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
    linarith
  have he : exp (-(v^2/2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  simp only [normalMajor,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,neg_div]
  linarith only [truncation_error hv, he, mul_le_mul_of_nonneg_right hp
    (exp_pos (-(v^2/2))).le]

end UpperCertificate
end Witsenhausen

