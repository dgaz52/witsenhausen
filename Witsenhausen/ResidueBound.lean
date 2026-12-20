module
public import Witsenhausen.LowerCertificate
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace ChainCertificate

/-! Transfer the nineteen-point lower estimate to the continuous Gaussian
control problem by exact integration over a centered residue interval. -/

noncomputable def window : Set ℝ := Icc (-(203/160 : ℝ)) (203/160)

private lemma shifted_sum {G : ℝ → ℝ} (hi : Integrable G) :
    Integrable (fun r => ∑ i ∈ Finset.range 19, G (source r i)) :=
  integrable_finsetSum _ fun _ _ => hi.comp_add_right _

theorem sum_over_window {G : ℝ → ℝ} (hi : Integrable G) (hn : ∀ x, 0 ≤ G x) :
    (∫ r in window, ∑ i ∈ Finset.range 19, G (source r i)) ≤ ∫ x, G x := by
  let a := fun i : ℕ => -(203/160:ℝ) + ((i:ℝ)-9)*(203/80)
  have e (i : ℕ) : (203/160:ℝ) + ((i:ℝ)-9)*(203/80) = a (i+1) := by
    unfold a
    push_cast
    ring
  have hi' (i : ℕ) (_hi : i ∈ Finset.range 19) :
      IntervalIntegrable (fun r => G (source r i)) volume (-(203/160:ℝ)) (203/160) :=
    (hi.comp_add_right _).intervalIntegrable
  unfold window
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num :
    -(203/160:ℝ) ≤ 203/160), intervalIntegral.integral_finsetSum hi']
  have h (k : ℕ) (_hk : k < 19) : IntervalIntegrable G volume (a k) (a (k+1)) :=
    hi.intervalIntegrable
  apply le_trans (b := ∫ x in a 0..a 19, G x)
  · rw [← intervalIntegral.sum_integral_adjacent_intervals h]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    unfold source
    rw [intervalIntegral.integral_comp_add_right, e]
  · rw [intervalIntegral.integral_of_le (by unfold a; norm_num : a 0 ≤ a 19)]
    exact setIntegral_le_integral hi (ae_of_all _ hn)

noncomputable def charge (f : ℝ → ℝ) (r : ℝ) :=
  (∑ i ∈ Finset.range 19, weight r i * (1/25 * (f (source r i) - source r i)^2)) +
    ∫ y, fourDensity (Finset.range 19) (weight r) (fun i => f (source r i)) 18 y

private lemma charge_measurable {f : ℝ → ℝ} (hf : Monotone f) : Measurable (charge f) := by
  let I := Finset.range 19
  let D (p : ℝ × ℝ) (k : ℕ) := likelihood (weight p.1) (fun i => f (source p.1 i)) p.2 k
  have hf' := hf.measurable
  have hl (k : ℕ) : Measurable (fun p => D p k) := by
    unfold D likelihood weight source
    have h := measurable_gaussianPDFReal 0 1
    fun_prop
  have hm (k : ℕ) : Measurable (fun p => mass I (D p) k) := by
    unfold mass
    by_cases h : k ∈ I
    · simpa [h] using hl k
    · simp [h]
  have hp (k : ℕ) : Measurable (fun p => previous I (D p) k) := by
    unfold previous
    by_cases h : k = 0
    · simp [h]
    · simpa [h] using hm (k-1)
  have hG (k : ℕ) : Measurable (fun p : ℝ × ℝ => gap (fun i => f (source p.1 i)) k) := by
    unfold gap source
    fun_prop
  have hh : Measurable (fun p : ℝ × ℝ =>
      fourDensity I (weight p.1) (fun i => f (source p.1 i)) 18 p.2) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    change Measurable (fun p => localCharge I (D p) (fun i => f (source p.1 i)) k)
    have hA := hm k
    have hB := hm (k+1)
    have hR := hm (k+2)
    have hU := hp k
    have hX := hG k
    have hY := hG (k-1)
    simp only [localCharge, coeff]
    fun_prop
  unfold charge
  refine Measurable.add ?_ hh.stronglyMeasurable.integral_prod_right'.measurable
  unfold weight source
  fun_prop

private lemma source_mono (r : ℝ) : Monotone (source r) := by
  intro i j hij
  unfold source
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  linarith

lemma charge_nonneg {f : ℝ → ℝ} (hf : Monotone f) (r : ℝ) : 0 ≤ charge f r := by
  unfold charge
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (integral_nonneg fun y => ?_)
  · unfold weight
    positivity
  · let s := fun i => f (source r i)
    have hs : Monotone s := hf.comp (source_mono r)
    let I := Finset.range 19
    let w := likelihood (weight r) s y
    have hw (i : ℕ) : 0 ≤ w i :=
      mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
    have hm (k : ℕ) : 0 ≤ mass I w k := by
      unfold mass
      split
      · exact hw _
      · exact le_rfl
    refine Finset.sum_nonneg fun k _ => ?_
    have hu : 0 ≤ previous I w k := by
      unfold previous
      split
      · exact le_rfl
      · exact hm _
    have ha := hm k
    have hb := hm (k+1)
    have hr := hm (k+2)
    have hg (i : ℕ) : 0 ≤ gap s i := sub_nonneg.mpr (hs (by omega))
    have hg1 := hg (k-1)
    have hg2 := hg k
    change 0 ≤ localCharge I w s k
    unfold localCharge coeff
    dsimp
    positivity

private lemma density_transfer (m : ℝ → ℝ) (hm : Integrable m stdGauss) :
    let G := fun x => exp (-x^2/50) * m (5⁻¹*x)
    Integrable G ∧ (∫ x, G x) = 5 * √(2*π) * (∫ u, m u ∂stdGauss) := by
  intro G
  let F := fun u => m u * gaussianPDFReal 0 1 u
  have hi : Integrable F := by
    rw [stdGauss_eq_withDensity, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hm
    simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using hm
  have he : (∫ u, m u ∂stdGauss) = ∫ u, F u := by
    rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
    simp only [F, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _),
      smul_eq_mul, mul_comm]
  have h : G = fun x => √(2*π) * F (5⁻¹*x) := by
    funext x
    simp only [G,F,gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      show -(5⁻¹*x)^2/2 = -x^2/50 by ring]
    field_simp
  rw [h, he, integral_const_mul, Measure.integral_comp_mul_left F 5⁻¹]
  refine ⟨((integrable_comp_mul_left_iff F (by norm_num : (5:ℝ)⁻¹ ≠ 0)).mpr hi).const_mul _, ?_⟩
  norm_num [smul_eq_mul]
  ring

/-- A finite-chain residue integral bounds the cost for every code.
The integrability proof is independent of the lower estimate itself. -/
theorem residue_code {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    let f := f_min (1/25) B H c
    Integrable (charge f) ∧
    (∫ r in window, charge f r) / (5*√(2*π)) ≤ M_val (1/25) 5 B H c := by
  intro f
  have hk : 0 < (1:ℝ)/25 := by norm_num
  have hf : Monotone f := f_min_mono hk hB H hc
  let m := m_c (1/25) B H c
  let G := fun x => exp (-x^2/50) * m x
  obtain ⟨hi,he⟩ := density_transfer _ (integrable_m_c_stdGauss hk hB 5 H hc)
  have eq : (fun x => exp (-x^2/50) * m (5*((5:ℝ)⁻¹*x))) = G := by
    funext x
    rw [show 5*((5:ℝ)⁻¹*x) = x by ring]
  change Integrable (fun x => exp (-x^2/50) * m (5*((5:ℝ)⁻¹*x))) at hi
  rw [eq] at hi
  change (∫ x, exp (-x^2/50) * m (5*((5:ℝ)⁻¹*x))) = _ at he
  rw [eq] at he
  have bound (r : ℝ) : charge f r ≤ ∑ i ∈ Finset.range 19, G (source r i) :=
    nineteen hB H hc r
  have hj := shifted_sum hi
  have hg : Integrable (charge f) := by
    refine hj.mono' (charge_measurable hf).aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (charge_nonneg hf r)]
    exact bound r
  refine ⟨hg, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm (M_val _ _ _ _ _), M_val, ← he]
  exact (integral_mono hg.integrableOn hj.integrableOn bound).trans
    (sum_over_window hi fun x => mul_nonneg (exp_pos _).le (m_c_nonneg hk.le _ _ _ _))

/-- The four-point integral for some monotone first state bounds the
classical optimum from below. -/
theorem residue_bound :
    ∃ f : ℝ → ℝ, Monotone f ∧ Integrable (charge f) ∧
      (∫ r in window, charge f r) / (5*√(2*π)) ≤ controlMinCost (1/25) 5 := by
  have hk : 0 < (1:ℝ)/25 := by norm_num
  have hB : (0:ℝ) ≤ 12 := by norm_num
  obtain ⟨c,hc,hmin⟩ := exists_minimizing_code hk hB 5 62
  rw [controlMinCost_eq_JStar, ← M_val_min_eq_JStar hk (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (2:ℝ) + 2*5 ≤ 12) (by norm_num : (2:ℝ)+2*5+2*5^2 ≤ 62) hc hmin]
  exact ⟨_, f_min_mono hk hB 62 hc, residue_code hB 62 hc⟩


noncomputable def chainMass (r : ℝ) := ∑ i ∈ Finset.range 19, weight r i

/-- The truncated chains together have no more mass than the full source. -/
theorem chain_mass_bound :
    Integrable chainMass ∧ (∫ r in window, chainMass r) ≤ 5*√(2*π) := by
  obtain ⟨hi, he⟩ := density_transfer (fun _ => 1) (integrable_const _)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hi he
  exact ⟨shifted_sum hi, (sum_over_window hi (fun _ => (exp_pos _).le)).trans_eq he⟩

/-- An additive error per unit mass transfers to an error of at most the
same size in the original problem. -/
theorem adjusted_residue_bound {ε : ℝ} (he : 0 ≤ ε) :
    ∃ f : ℝ → ℝ, Monotone f ∧ Integrable (charge f) ∧
      (∫ r in window, charge f r + ε * chainMass r) / (5*√(2*π)) - ε ≤
        controlMinCost (1/25) 5 := by
  obtain ⟨f,hf,hi,h⟩ := residue_bound
  obtain ⟨hm,hm'⟩ := chain_mass_bound
  refine ⟨f,hf,hi,?_⟩
  rw [integral_add hi.integrableOn (hm.const_mul ε).integrableOn, integral_const_mul, add_div]
  have hz := (div_le_iff₀ (by positivity : 0 < 5*√(2*π))).mpr
    (mul_le_mul_of_nonneg_left hm' he)
  linarith only [h,hz]

/-- Exact arithmetic check of the reported block totals. This checks the
combination of the printed numbers, not that the dynamic program returns them. -/
theorem block_checksum :
    2 * (7716525769541 + 7716150195168 + 7715888400363 + 7715751869882 + 771570559867)
       - 771673203085 - 771570559867 = (61728529826690 : ℕ) := by norm_num

/-- The numerical result of the chapter's final arithmetic expression.
No assertion about the validity of the input checksum is used here. -/
theorem arithmetic_margin :
    let d := (203:ℝ)/80
    let q := d/80
    let W := q * 61728529826690 / 10^12
    let ε := (1/100 + 1/8 : ℝ) * (1/80)^2
    0.1561947 < ((1 - 0.4*q^2/12)*W - 0.05*d*q^2/12) / (5*√(2*π)) - ε := by
  have hpi : √(2*π) ≤ 2.5066283 :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d20]⟩
  intro d q W ε
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpi (by norm_num : (0:ℝ) ≤ 5)) (by unfold ε; positivity))
  norm_num [W,q,d,ε]

end ChainCertificate
end Witsenhausen

