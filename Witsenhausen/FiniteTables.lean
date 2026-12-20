module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.PosteriorGaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-!
# Witsenhausen's Counterexample — Chapter 2 (Sections 2.3, 2.4, 2.5):
# Gaussian Tails, Clipped Division Stability, and Finite Rational Table Selection

This file formalizes Sections 2.3, 2.4, and 2.5 of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Standard Gaussian tail probability & second-moment tail bounds (Section 2.3)**:
   - `stdGauss_mgf`: `E[exp(t Z)] = exp(t² / 2)` for `Z ~ N(0, 1)`.
   - `stdGauss_tail_prob_le_sharp`: `P(|Z| > R) ≤ 2 exp(-R² / 2)` for `R ≥ 0`.
   - `stdGauss_tail_prob_le`: `P(|Z| > R) ≤ 2 exp(-R² / 4)` for `R ≥ 0`.
   - `integral_pow_four_stdGauss`: `E[Z⁴] = 3`.
   - `stdGauss_tail_sq_integral_le`: `∫_{|z| > R} z² dN(0,1) ≤ 3 exp(-R² / 4)` for `R ≥ 0`.
2. **Clipped division stability & decoder Lipschitz bounds (Sections 2.3 & 2.4)**:
   - `clip_lip`, `clip_lip_both`
   - `clipped_div_diff_le`
   - `denomFloor_lip`, `denomFloor_ge_of_abs_le`
   - `clippedDecoder_lip_bound`
3. **Finite rational table selection & Theorem 2.1 cost/selection assembly (Sections 2.4 & 2.5)**:
   - `stageEta` (`η p = 2^(-p) / 32`)
   - `table_selection_theorem`: all four Section 2.5 guarantees
   - `table_selection_valueSeries_tsum_eq`: connection to `valueSeries_tsum_eq` from
     `Witsenhausen.ValueSeries`
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Standard Gaussian tail probability & second-moment tail bounds (Section 2.3) -/

/-- Helper: `stdGauss` equals `volume.withDensity (gaussianPDF 0 1)`. -/
lemma stdGauss_eq_withDensity :
    stdGauss = volume.withDensity (gaussianPDF 0 1) := by
  unfold stdGauss
  exact gaussianReal_of_var_ne_zero 0 one_ne_zero

/-- Pointwise completing-the-square identity for the standard Gaussian PDF:
`exp (t * z) * gaussianPDFReal 0 1 z = exp (t ^ 2 / 2) * gaussianPDFReal 0 1 (z - t)`. -/
lemma exp_mul_gaussianPDFReal_eq (t z : ℝ) :
    Real.exp (t * z) * gaussianPDFReal 0 1 z =
      Real.exp (t ^ 2 / 2) * gaussianPDFReal 0 1 (z - t) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have h : Real.exp (t * z) * ((√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2)) =
      (√(2 * π))⁻¹ * (Real.exp (t * z) * Real.exp (-z ^ 2 / 2)) := by ring
  have h2 : Real.exp (t ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-(z - t) ^ 2 / 2)) =
      (√(2 * π))⁻¹ * (Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2)) := by ring
  rw [h, h2, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- `z ↦ exp (t * z)` is integrable under `stdGauss` for every `t : ℝ`. -/
lemma integrable_exp_mul_stdGauss (t : ℝ) :
    Integrable (fun z : ℝ => Real.exp (t * z)) stdGauss := by
  rw [stdGauss_eq_withDensity,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ (fun z => gaussianPDF_lt_top))]
  have heq : (fun z : ℝ => Real.exp (t * z) * (gaussianPDF 0 1 z).toReal) =
      fun z => Real.exp (t ^ 2 / 2) * gaussianPDFReal 0 1 (z - t) := by
    ext z
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z),
        exp_mul_gaussianPDFReal_eq]
  rw [heq]
  exact ((integrable_gaussianPDFReal 0 1).comp_sub_right t).const_mul (Real.exp (t ^ 2 / 2))

/-- Moment generating function of the standard Gaussian: `E[exp (t Z)] = exp (t² / 2)`. -/
theorem stdGauss_mgf (t : ℝ) :
    ∫ z : ℝ, Real.exp (t * z) ∂stdGauss = Real.exp (t ^ 2 / 2) := by
  rw [stdGauss_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ (fun z => gaussianPDF_lt_top))]
  have heq : (fun z : ℝ => (gaussianPDF 0 1 z).toReal • Real.exp (t * z)) =
      fun z => Real.exp (t ^ 2 / 2) * gaussianPDFReal 0 1 (z - t) := by
    ext z
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), smul_eq_mul,
        mul_comm, exp_mul_gaussianPDFReal_eq]
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun z => gaussianPDFReal 0 1 z) t,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- One-sided upper Gaussian tail Chernoff bound: for `R ≥ 0`,
`P(Z > R) ≤ exp (-R² / 2)`. -/
lemma stdGauss_upper_tail_le {R : ℝ} (hR : 0 ≤ R) :
    (stdGauss {z : ℝ | R < z}).toReal ≤ Real.exp (-R ^ 2 / 2) := by
  set S : Set ℝ := {z : ℝ | R < z}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const measurable_id
  have h1 : Real.exp (R ^ 2) * (stdGauss S).toReal =
      ∫ _ in S, Real.exp (R ^ 2) ∂stdGauss := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have h2 : ∫ _ in S, Real.exp (R ^ 2) ∂stdGauss ≤
      ∫ z in S, Real.exp (R * z) ∂stdGauss := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      (integrable_exp_mul_stdGauss R).integrableOn hS_meas ?_
    intro z hz
    apply Real.exp_le_exp.mpr
    have hlt : R < z := hz
    nlinarith
  have h3 : ∫ z in S, Real.exp (R * z) ∂stdGauss ≤
      ∫ z, Real.exp (R * z) ∂stdGauss :=
    setIntegral_le_integral (integrable_exp_mul_stdGauss R)
      (ae_of_all _ (fun z => le_of_lt (Real.exp_pos _)))
  have h4 : Real.exp (R ^ 2) * (stdGauss S).toReal ≤ Real.exp (R ^ 2 / 2) := by
    calc Real.exp (R ^ 2) * (stdGauss S).toReal
        = ∫ _ in S, Real.exp (R ^ 2) ∂stdGauss := h1
      _ ≤ ∫ z in S, Real.exp (R * z) ∂stdGauss := h2
      _ ≤ ∫ z, Real.exp (R * z) ∂stdGauss := h3
      _ = Real.exp (R ^ 2 / 2) := stdGauss_mgf R
  have hpos : 0 < Real.exp (R ^ 2) := Real.exp_pos _
  have h5 : (stdGauss S).toReal ≤ Real.exp (R ^ 2 / 2) / Real.exp (R ^ 2) :=
    (le_div_iff₀' hpos).mpr h4
  rw [← Real.exp_sub] at h5
  have hexp : R ^ 2 / 2 - R ^ 2 = -R ^ 2 / 2 := by ring
  rwa [hexp] at h5

/-- One-sided lower Gaussian tail Chernoff bound: for `R ≥ 0`,
`P(Z < -R) ≤ exp (-R² / 2)`. -/
lemma stdGauss_lower_tail_le {R : ℝ} (hR : 0 ≤ R) :
    (stdGauss {z : ℝ | z < -R}).toReal ≤ Real.exp (-R ^ 2 / 2) := by
  set S : Set ℝ := {z : ℝ | z < -R}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_id measurable_const
  have h1 : Real.exp (R ^ 2) * (stdGauss S).toReal =
      ∫ _ in S, Real.exp (R ^ 2) ∂stdGauss := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have h2 : ∫ _ in S, Real.exp (R ^ 2) ∂stdGauss ≤
      ∫ z in S, Real.exp ((-R) * z) ∂stdGauss := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      (integrable_exp_mul_stdGauss (-R)).integrableOn hS_meas ?_
    intro z hz
    apply Real.exp_le_exp.mpr
    have hlt : z < -R := hz
    nlinarith
  have h3 : ∫ z in S, Real.exp ((-R) * z) ∂stdGauss ≤
      ∫ z, Real.exp ((-R) * z) ∂stdGauss :=
    setIntegral_le_integral (integrable_exp_mul_stdGauss (-R))
      (ae_of_all _ (fun z => le_of_lt (Real.exp_pos _)))
  have h4 : Real.exp (R ^ 2) * (stdGauss S).toReal ≤ Real.exp (R ^ 2 / 2) := by
    calc Real.exp (R ^ 2) * (stdGauss S).toReal
        = ∫ _ in S, Real.exp (R ^ 2) ∂stdGauss := h1
      _ ≤ ∫ z in S, Real.exp ((-R) * z) ∂stdGauss := h2
      _ ≤ ∫ z, Real.exp ((-R) * z) ∂stdGauss := h3
      _ = Real.exp ((-R) ^ 2 / 2) := stdGauss_mgf (-R)
      _ = Real.exp (R ^ 2 / 2) := by ring_nf
  have hpos : 0 < Real.exp (R ^ 2) := Real.exp_pos _
  have h5 : (stdGauss S).toReal ≤ Real.exp (R ^ 2 / 2) / Real.exp (R ^ 2) :=
    (le_div_iff₀' hpos).mpr h4
  rw [← Real.exp_sub] at h5
  have hexp : R ^ 2 / 2 - R ^ 2 = -R ^ 2 / 2 := by ring
  rwa [hexp] at h5

/-- Sharp two-sided standard Gaussian tail probability bound: for `R ≥ 0`,
`P(|Z| > R) ≤ 2 exp (-R² / 2)`. -/
theorem stdGauss_tail_prob_le_sharp {R : ℝ} (hR : 0 ≤ R) :
    (stdGauss {z : ℝ | R < |z|}).toReal ≤ 2 * Real.exp (-R ^ 2 / 2) := by
  have hsub : {z : ℝ | R < |z|} ⊆ {z : ℝ | R < z} ∪ {z : ℝ | z < -R} := by
    intro z hz
    have hz' : R < |z| := hz
    rcases lt_abs.mp hz' with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (show z < -R by linarith)
  have hmu : stdGauss {z : ℝ | R < |z|} ≤
      stdGauss {z : ℝ | R < z} + stdGauss {z : ℝ | z < -R} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have htoReal : (stdGauss {z : ℝ | R < |z|}).toReal ≤
      (stdGauss {z : ℝ | R < z}).toReal + (stdGauss {z : ℝ | z < -R}).toReal := by
    calc (stdGauss {z : ℝ | R < |z|}).toReal
        ≤ (stdGauss {z : ℝ | R < z} + stdGauss {z : ℝ | z < -R}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      _ = (stdGauss {z : ℝ | R < z}).toReal + (stdGauss {z : ℝ | z < -R}).toReal :=
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  have hu := stdGauss_upper_tail_le hR
  have hl := stdGauss_lower_tail_le hR
  linarith

/-- Section 2.3 standard Gaussian tail probability bound: for `R ≥ 0`,
`P(|Z| > R) ≤ 2 exp (-R² / 4)`. -/
theorem stdGauss_tail_prob_le {R : ℝ} (hR : 0 ≤ R) :
    (stdGauss {z : ℝ | R < |z|}).toReal ≤ 2 * Real.exp (-R ^ 2 / 4) := by
  have hsharp := stdGauss_tail_prob_le_sharp hR
  have hexp : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-R ^ 2 / 4) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

/-- `z ↦ z^4` is integrable under `stdGauss`. -/
lemma integrable_pow_four_stdGauss :
    Integrable (fun z : ℝ => z ^ 4) stdGauss := by
  have h4 := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 4
  have hint : Integrable (fun z : ℝ => ‖z‖ ^ 4) stdGauss := by
    simpa [stdGauss] using h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have heq : (fun z : ℝ => z ^ 4) = fun z => ‖z‖ ^ 4 := by
    ext z
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rwa [heq]

/-- Antiderivative identity for the fourth Gaussian moment:
`d/dz (-(z^3 + 3z) * exp (-z^2 / 2)) = (z^4 - 3) * exp (-z^2 / 2)`. -/
lemma hasDerivAt_fourth_moment_antideriv (z : ℝ) :
    HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2))
      ((z ^ 4 - 3) * Real.exp (-z ^ 2 / 2)) z := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x)) (-(3 * z ^ 2 + 3)) z := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 3 + 3 * x) (3 * z ^ 2 + 3) z := by
      have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * z ^ 2) z := by
        simpa using hasDerivAt_pow 3 z
      have h3x : HasDerivAt (fun x : ℝ => 3 * x) 3 z := by
        simpa using (hasDerivAt_id z).const_mul (3 : ℝ)
      exact hx3.add h3x
    exact hp.neg
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
      (Real.exp (-z ^ 2 / 2) * (-z)) z := by
    have harg : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-z) z := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hneg : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * z)) z := hx2.neg
      have hdiv : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-(2 * z) / 2) z := hneg.div_const 2
      have hsimp : -(2 * z) / 2 = -z := by ring
      rwa [hsimp] at hdiv
    exact harg.exp
  have hprod := h1.mul h2
  convert hprod using 1
  ring

/-- Limit at `+∞` and `-∞` of the fourth-moment antiderivative is `0`. -/
lemma tendsto_fourth_moment_antideriv_zero_atTop :
    Tendsto (fun x : ℝ => -(x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖-(x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2)‖ ≤ 32 / x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hpoly : |x ^ 3 + 3 * x| ≤ 4 * x ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      nlinarith
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 8 / x ^ 4 := by
      have h1 : (x ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
        have h := Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) 2
        simpa [Nat.factorial] using h
      have h2 : x ^ 4 / 8 ≤ Real.exp (x ^ 2 / 2) := by linarith
      have hx4 : 0 < x ^ 4 := by positivity
      have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
      rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, inv_eq_one_div]
      rw [div_le_div_iff₀ hexp_pos hx4]
      linarith
    calc |x ^ 3 + 3 * x| * Real.exp (-x ^ 2 / 2)
        ≤ (4 * x ^ 3) * (8 / x ^ 4) :=
          mul_le_mul hpoly hexp (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 32 / x := by
          have hx0 : x ≠ 0 := by linarith
          field_simp [hx0]
          ring
  refine squeeze_zero_norm' hbound ?_
  have h : Tendsto (fun x : ℝ => (32 : ℝ) * x⁻¹) atTop (𝓝 (32 * 0)) :=
    tendsto_inv_atTop_zero.const_mul 32
  rw [mul_zero] at h
  exact h.congr (fun x => by rw [div_eq_mul_inv])

lemma tendsto_fourth_moment_antideriv_zero_atBot :
    Tendsto (fun x : ℝ => -(x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have hcomp := tendsto_fourth_moment_antideriv_zero_atTop.comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun x : ℝ => -(-((-x) ^ 3 + 3 * (-x)) * Real.exp (-(-x) ^ 2 / 2)))
      atBot (𝓝 (-0)) := hcomp.neg
  simp only [neg_zero] at hneg
  refine hneg.congr (fun x => ?_)
  ring_nf

/-- Standard Gaussian fourth moment: `E[Z⁴] = 3`. -/
theorem integral_pow_four_stdGauss :
    ∫ z : ℝ, z ^ 4 ∂stdGauss = 3 := by
  rw [stdGauss_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ (fun z => gaussianPDF_lt_top))]
  have hsub_int : ∫ z : ℝ, (z ^ 4 - 3) * Real.exp (-z ^ 2 / 2) = 0 := by
    have hint_z4 : Integrable (fun z : ℝ => z ^ 4 * Real.exp (-z ^ 2 / 2)) volume := by
      have h := integrable_pow_four_stdGauss
      rw [stdGauss_eq_withDensity,
          integrable_withDensity_iff (measurable_gaussianPDF 0 1)
            (ae_of_all _ (fun z => gaussianPDF_lt_top))] at h
      have heq : (fun z : ℝ => z ^ 4 * Real.exp (-z ^ 2 / 2)) =
          fun z => √(2 * π) * (z ^ 4 * (gaussianPDF 0 1 z).toReal) := by
        ext z
        rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
        unfold gaussianPDFReal
        simp only [NNReal.coe_one, sub_zero, mul_one]
        have hpos : √(2 * π) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hpos]
      rw [heq]
      exact h.const_mul _
    have hint_3 : Integrable (fun z : ℝ => 3 * Real.exp (-z ^ 2 / 2)) volume := by
      have h : Integrable (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      have heq : (fun z : ℝ => 3 * Real.exp (-z ^ 2 / 2)) =
          fun z => 3 * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
        ext z; congr 2; ring
      rw [heq]
      exact h.const_mul 3
    have hint : Integrable (fun z : ℝ => (z ^ 4 - 3) * Real.exp (-z ^ 2 / 2)) volume := by
      have heq : (fun z : ℝ => (z ^ 4 - 3) * Real.exp (-z ^ 2 / 2)) =
          fun z => z ^ 4 * Real.exp (-z ^ 2 / 2) - 3 * Real.exp (-z ^ 2 / 2) := by
        ext z; ring
      rw [heq]
      exact hint_z4.sub hint_3
    have hftc := integral_of_hasDerivAt_of_tendsto hasDerivAt_fourth_moment_antideriv hint
      tendsto_fourth_moment_antideriv_zero_atBot tendsto_fourth_moment_antideriv_zero_atTop
    simpa using hftc
  have hpdf_eq : (fun z : ℝ => (gaussianPDF 0 1 z).toReal • z ^ 4) =
      fun z => (√(2 * π))⁻¹ * ((z ^ 4 - 3) * Real.exp (-z ^ 2 / 2)) +
        3 * gaussianPDFReal 0 1 z := by
    ext z
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), smul_eq_mul]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, sub_zero, mul_one]
    ring
  rw [hpdf_eq]
  have hint_diff : Integrable (fun z : ℝ => (√(2 * π))⁻¹ * ((z ^ 4 - 3) * Real.exp (-z ^ 2 / 2))) volume := by
    have h := integrable_pow_four_stdGauss
    rw [stdGauss_eq_withDensity,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ (fun z => gaussianPDF_lt_top))] at h
    have heq : (fun z : ℝ => (√(2 * π))⁻¹ * ((z ^ 4 - 3) * Real.exp (-z ^ 2 / 2))) =
        fun z => z ^ 4 * (gaussianPDF 0 1 z).toReal - 3 * gaussianPDFReal 0 1 z := by
      ext z
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, sub_zero, mul_one]
      ring
    rw [heq]
    exact h.sub ((integrable_gaussianPDFReal 0 1).const_mul 3)
  rw [integral_add hint_diff ((integrable_gaussianPDFReal 0 1).const_mul 3),
      integral_const_mul, hsub_int, mul_zero, zero_add,
      integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- Elementary Cauchy-Schwarz on a measurable set `S` for a finite measure `μ`:
`(∫ z in S, g z ∂μ)^2 ≤ (μ S).toReal * ∫ z, (g z)^2 ∂μ`. -/
lemma sq_setIntegral_le_measure_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {g : Ω → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    (∫ ω in S, g ω ∂μ) ^ 2 ≤ (μ S).toReal * ∫ ω, (g ω) ^ 2 ∂μ := by
  set a : ℝ := ∫ ω in S, g ω ∂μ
  set b : ℝ := (μ S).toReal
  set c : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * b - 2 * lam * a + c := by
    intro lam
    have hnn : 0 ≤ ∫ ω, (lam * S.indicator (fun _ => (1 : ℝ)) ω - g ω) ^ 2 ∂μ :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hind_sq : ∀ ω : Ω, (S.indicator (fun _ => (1 : ℝ)) ω) ^ 2 =
        S.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hω : ω ∈ S <;> simp [hω]
    have hexpand : (fun ω => (lam * S.indicator (fun _ => (1 : ℝ)) ω - g ω) ^ 2) =
        fun ω => lam ^ 2 * S.indicator (fun _ => (1 : ℝ)) ω -
          2 * lam * S.indicator g ω + (g ω) ^ 2 := by
      ext ω
      by_cases hω : ω ∈ S
      · simp [hω]; ring
      · simp [hω]
    rw [hexpand] at hnn
    have hi1 : Integrable (fun ω => S.indicator (fun _ => (1 : ℝ)) ω) μ :=
      (integrable_const (1 : ℝ)).indicator hS
    have hi2 : Integrable (fun ω => S.indicator g ω) μ := hg.indicator hS
    have h12 : Integrable (fun ω => lam ^ 2 * S.indicator (fun _ => (1 : ℝ)) ω -
        2 * lam * S.indicator g ω) μ :=
      (hi1.const_mul (lam ^ 2)).sub (hi2.const_mul (2 * lam))
    rw [integral_add h12 hg2, integral_sub (hi1.const_mul (lam ^ 2)) (hi2.const_mul (2 * lam)),
        integral_const_mul, integral_const_mul,
        integral_indicator hS, integral_indicator hS, setIntegral_const] at hnn
    simp only [smul_eq_mul, mul_one, Measure.real] at hnn
    exact hnn
  have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by
      by_contra hane
      have h := hquad ((c + 1) / (2 * a))
      rw [hb0, mul_zero, zero_sub] at h
      have hsimp : 2 * ((c + 1) / (2 * a)) * a = c + 1 := by
        field_simp [hane]
      linarith
    rw [ha0, hb0]
    norm_num
  · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    have h := hquad (a / b)
    have hmul : 0 ≤ b * ((a / b) ^ 2 * b - 2 * (a / b) * a + c) :=
      mul_nonneg hb_nn h
    have hsimp : b * ((a / b) ^ 2 * b - 2 * (a / b) * a + c) = b * c - a ^ 2 := by
      field_simp [hb0]
      ring
    linarith

/-- Section 2.3 standard Gaussian second-moment tail bound: for `R ≥ 0`,
`∫_{|z| > R} z² dN(0, 1) ≤ 3 * exp (-R² / 4)`. -/
theorem stdGauss_tail_sq_integral_le {R : ℝ} (hR : 0 ≤ R) :
    ∫ z in {z : ℝ | R < |z|}, z ^ 2 ∂stdGauss ≤ 3 * Real.exp (-R ^ 2 / 4) := by
  set S : Set ℝ := {z : ℝ | R < |z|}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hcs := sq_setIntegral_le_measure_mul_integral_sq stdGauss hS_meas
    integrable_sq_stdGauss (by
      have heq : (fun z : ℝ => (z ^ 2) ^ 2) = fun z => z ^ 4 := by ext z; ring
      rw [heq]
      exact integrable_pow_four_stdGauss)
  have hpow4 : ∫ z : ℝ, (z ^ 2) ^ 2 ∂stdGauss = 3 := by
    have heq : (fun z : ℝ => (z ^ 2) ^ 2) = fun z => z ^ 4 := by ext z; ring
    rw [heq]
    exact integral_pow_four_stdGauss
  rw [hpow4] at hcs
  have htail := stdGauss_tail_prob_le_sharp hR
  have hlhs_nn : 0 ≤ ∫ z in S, z ^ 2 ∂stdGauss :=
    setIntegral_nonneg hS_meas (fun z _ => sq_nonneg z)
  have hrhs_nn : 0 ≤ 3 * Real.exp (-R ^ 2 / 4) := by positivity
  have hsq : (∫ z in S, z ^ 2 ∂stdGauss) ^ 2 ≤ (3 * Real.exp (-R ^ 2 / 4)) ^ 2 := by
    have hexp_sq : (Real.exp (-R ^ 2 / 4)) ^ 2 = Real.exp (-R ^ 2 / 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc (∫ z in S, z ^ 2 ∂stdGauss) ^ 2
        ≤ (stdGauss S).toReal * 3 := hcs
      _ ≤ (2 * Real.exp (-R ^ 2 / 2)) * 3 := by linarith
      _ ≤ 9 * Real.exp (-R ^ 2 / 2) := by
          have : 0 ≤ Real.exp (-R ^ 2 / 2) := le_of_lt (Real.exp_pos _)
          linarith
      _ = (3 * Real.exp (-R ^ 2 / 4)) ^ 2 := by
          rw [mul_pow, hexp_sq]
          ring
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-! ### Section 2: Clipped division stability & decoder Lipschitz bounds (Sections 2.3 & 2.4) -/

/-- Helper: `|max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂|`. -/
lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  constructor
  · have h1 : a₂ - a₁ ≤ |a₁ - a₂| := by
      have := le_abs_self (a₂ - a₁)
      rw [abs_sub_comm] at this
      exact this
    have h2 : b₂ - b₁ ≤ |b₁ - b₂| := by
      have := le_abs_self (b₂ - b₁)
      rw [abs_sub_comm] at this
      exact this
    have hmax : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| := by
      apply max_le
      · linarith [le_max_left a₁ b₁, le_max_left |a₁ - a₂| |b₁ - b₂|]
      · linarith [le_max_right a₁ b₁, le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith
  · have h1 : a₁ - a₂ ≤ |a₁ - a₂| := le_abs_self (a₁ - a₂)
    have h2 : b₁ - b₂ ≤ |b₁ - b₂| := le_abs_self (b₁ - b₂)
    have hmax : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| := by
      apply max_le
      · linarith [le_max_left a₂ b₂, le_max_left |a₁ - a₂| |b₁ - b₂|]
      · linarith [le_max_right a₂ b₂, le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith

/-- Helper: `|min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂|`. -/
lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have hmin : ∀ a b : ℝ, min a b = -max (-a) (-b) := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [hmin a₁ b₁, hmin a₂ b₂]
  have h : -max (-a₁) (-b₁) - -max (-a₂) (-b₂) = -(max (-a₁) (-b₁) - max (-a₂) (-b₂)) := by ring
  rw [h, abs_neg]
  have h1 := abs_max_sub_max_le (-a₁) (-b₁) (-a₂) (-b₂)
  have ha : |(-a₁) - (-a₂)| = |a₁ - a₂| := by
    rw [show (-a₁) - (-a₂) = -(a₁ - a₂) by ring, abs_neg]
  have hb : |(-b₁) - (-b₂)| = |b₁ - b₂| := by
    rw [show (-b₁) - (-b₂) = -(b₁ - b₂) by ring, abs_neg]
  rwa [ha, hb] at h1

/-- Clipping with fixed threshold `L ≥ 0` is 1-Lipschitz: `|clip L x - clip L y| ≤ |x - y|`. -/
theorem clip_lip {L : ℝ} (_hL : 0 ≤ L) (x y : ℝ) :
    |clip L x - clip L y| ≤ |x - y| := by
  unfold clip
  calc |max (-L) (min L x) - max (-L) (min L y)|
      ≤ max |(-L) - (-L)| |min L x - min L y| := abs_max_sub_max_le _ _ _ _
    _ = |min L x - min L y| := by simp [abs_nonneg]
    _ ≤ max |L - L| |x - y| := abs_min_sub_min_le _ _ _ _
    _ = |x - y| := by simp [abs_nonneg]

/-- Clipping with moving thresholds `L₁, L₂`:
`|clip L₁ x - clip L₂ y| ≤ |L₁ - L₂| + |x - y|`. -/
theorem clip_lip_both (L₁ L₂ x y : ℝ) :
    |clip L₁ x - clip L₂ y| ≤ |L₁ - L₂| + |x - y| := by
  unfold clip
  have h1 : |max (-L₁) (min L₁ x) - max (-L₂) (min L₂ y)| ≤
      max |(-L₁) - (-L₂)| |min L₁ x - min L₂ y| := abs_max_sub_max_le _ _ _ _
  have h2 : |min L₁ x - min L₂ y| ≤ max |L₁ - L₂| |x - y| := abs_min_sub_min_le _ _ _ _
  have h3 : |(-L₁) - (-L₂)| = |L₁ - L₂| := by
    rw [show (-L₁) - (-L₂) = -(L₁ - L₂) by ring, abs_neg]
  rw [h3] at h1
  have h4 : max |L₁ - L₂| |min L₁ x - min L₂ y| ≤ max |L₁ - L₂| |x - y| := by
    apply max_le (le_max_left _ _) h2
  have h5 : max |L₁ - L₂| |x - y| ≤ |L₁ - L₂| + |x - y| :=
    max_le (by linarith [abs_nonneg (x - y)]) (by linarith [abs_nonneg (L₁ - L₂)])
  linarith

/-- Section 2.3 clipped division stability bound:
for `b₀ > 0`, `K ≥ 0`, `L ≥ 0`, if `|A₁ - A₂| ≤ δ`, `|A₁' - A₂'| ≤ δ`, and `|A₁'| ≤ K`, then
`|clip L (A₁' / max b₀ A₁) - clip L (A₂' / max b₀ A₂)| ≤ (b₀⁻¹ + K * b₀⁻²) * δ`. -/
theorem clipped_div_diff_le {b₀ K L A₁ A₂ A₁' A₂' δ : ℝ}
    (hb₀ : 0 < b₀) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : |A₁ - A₂| ≤ δ) (hA' : |A₁' - A₂'| ≤ δ) (hK_bound : |A₁'| ≤ K) :
    |clip L (A₁' / max b₀ A₁) - clip L (A₂' / max b₀ A₂)| ≤
      (b₀⁻¹ + K * b₀⁻¹ ^ 2) * δ := by
  set d₁ : ℝ := max b₀ A₁
  set d₂ : ℝ := max b₀ A₂
  have hd₁ : b₀ ≤ d₁ := le_max_left b₀ A₁
  have hd₂ : b₀ ≤ d₂ := le_max_left b₀ A₂
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hb₀ hd₁
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hb₀ hd₂
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hA
  have hclip : |clip L (A₁' / d₁) - clip L (A₂' / d₂)| ≤ |A₁' / d₁ - A₂' / d₂| :=
    clip_lip hL _ _
  have hsplit : A₁' / d₁ - A₂' / d₂ =
      (A₁' - A₂') / d₂ + A₁' * (d₂ - d₁) / (d₁ * d₂) := by
    field_simp [ne_of_gt hd₁_pos, ne_of_gt hd₂_pos]
    ring
  have hd_diff : |d₂ - d₁| ≤ δ := by
    calc |d₂ - d₁| = |max b₀ A₂ - max b₀ A₁| := rfl
      _ ≤ max |b₀ - b₀| |A₂ - A₁| := abs_max_sub_max_le _ _ _ _
      _ = |A₂ - A₁| := by simp [abs_nonneg]
      _ = |A₁ - A₂| := abs_sub_comm _ _
      _ ≤ δ := hA
  have hterm1 : |(A₁' - A₂') / d₂| ≤ b₀⁻¹ * δ := by
    rw [abs_div, abs_of_pos hd₂_pos]
    calc |A₁' - A₂'| / d₂ ≤ δ / d₂ := div_le_div_of_nonneg_right hA' (le_of_lt hd₂_pos)
      _ ≤ δ / b₀ := div_le_div_of_nonneg_left hδ_nn hb₀ hd₂
      _ = b₀⁻¹ * δ := by rw [div_eq_inv_mul]
  have hterm2 : |A₁' * (d₂ - d₁) / (d₁ * d₂)| ≤ K * b₀⁻¹ ^ 2 * δ := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
    have hnum : |A₁'| * |d₂ - d₁| ≤ K * δ :=
      mul_le_mul hK_bound hd_diff (abs_nonneg _) hK
    have hden : b₀ * b₀ ≤ d₁ * d₂ :=
      mul_le_mul hd₁ hd₂ (le_of_lt hb₀) (le_of_lt hd₁_pos)
    calc |A₁'| * |d₂ - d₁| / (d₁ * d₂)
        ≤ (K * δ) / (d₁ * d₂) := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hd₁_pos hd₂_pos))
      _ ≤ (K * δ) / (b₀ * b₀) :=
          div_le_div_of_nonneg_left (mul_nonneg hK hδ_nn) (mul_pos hb₀ hb₀) hden
      _ = K * b₀⁻¹ ^ 2 * δ := by
          field_simp [ne_of_gt hb₀]
  have htri : |A₁' / d₁ - A₂' / d₂| ≤ |(A₁' - A₂') / d₂| + |A₁' * (d₂ - d₁) / (d₁ * d₂)| := by
    rw [hsplit]
    exact abs_add_le _ _
  linarith

/-- Lipschitz bound for `denomFloor H y = exp (-H * (1 + |y|))`:
for `H ≥ 0`, `|denomFloor H y₁ - denomFloor H y₂| ≤ H * |y₁ - y₂|`. -/
theorem denomFloor_lip {H : ℝ} (hH : 0 ≤ H) (y₁ y₂ : ℝ) :
    |denomFloor H y₁ - denomFloor H y₂| ≤ H * |y₁ - y₂| := by
  unfold denomFloor
  -- `exp` is 1-Lipschitz on `(-∞, 0]`: for `a ≤ b ≤ 0`, `exp b - exp a ≤ b - a`.
  have hexp_lip : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a b]
      exact this b a hb ha (le_of_not_ge hab)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    have h1 : Real.exp (a - b) ≥ 1 + (a - b) := by
      have := Real.add_one_le_exp (a - b)
      linarith
    have h2 : Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos b))
    have h3 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have h4 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    have h5 : Real.exp b * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    linarith
  have ha : -H * (1 + |y₁|) ≤ 0 := by nlinarith [abs_nonneg y₁]
  have hb : -H * (1 + |y₂|) ≤ 0 := by nlinarith [abs_nonneg y₂]
  calc |Real.exp (-H * (1 + |y₁|)) - Real.exp (-H * (1 + |y₂|))|
      ≤ |-H * (1 + |y₁|) - (-H * (1 + |y₂|))| := hexp_lip _ _ ha hb
    _ = |H * (|y₂| - |y₁|)| := by congr 1; ring
    _ = H * |(|y₂| - |y₁|)| := by rw [abs_mul, abs_of_nonneg hH]
    _ ≤ H * |y₂ - y₁| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le y₂ y₁) hH
    _ = H * |y₁ - y₂| := by rw [abs_sub_comm]

/-- Lower bound on `denomFloor H y` for `|y| ≤ S` (`H ≥ 0`):
`denomFloor H S ≤ denomFloor H y`. -/
lemma denomFloor_ge_of_abs_le {H S y : ℝ} (hH : 0 ≤ H) (hS : 0 ≤ S) (hy : |y| ≤ S) :
    denomFloor H S ≤ denomFloor H y := by
  unfold denomFloor
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg hS]
  nlinarith

/-- Section 2.4 Lipschitz bound for the safeguarded clipped decoder `g = clippedDecoder B H A A'`:
on `[-S, S]`, if `A` and `A'` are `K`-Lipschitz with `|A'| ≤ K`, `denomFloor H y ≥ b₀ > 0`,
and `denomFloor H` is `H`-Lipschitz (`H ≥ 0`), then `g` has Lipschitz constant at most
`G = 2 + K / b₀ + K * (K + H) / b₀ ^ 2`. -/
theorem clippedDecoder_lip_bound {B H S K b₀ : ℝ} {A A' : ℝ → ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hb₀ : 0 < b₀)
    (hA_lip : ∀ y₁ ∈ Set.Icc (-S) S, ∀ y₂ ∈ Set.Icc (-S) S, |A y₁ - A y₂| ≤ K * |y₁ - y₂|)
    (hA'_lip : ∀ y₁ ∈ Set.Icc (-S) S, ∀ y₂ ∈ Set.Icc (-S) S, |A' y₁ - A' y₂| ≤ K * |y₁ - y₂|)
    (hA'_bound : ∀ y ∈ Set.Icc (-S) S, |A' y| ≤ K)
    (hfloor : ∀ y ∈ Set.Icc (-S) S, b₀ ≤ denomFloor H y) :
    ∀ y₁ ∈ Set.Icc (-S) S, ∀ y₂ ∈ Set.Icc (-S) S,
      |clippedDecoder B H A A' y₁ - clippedDecoder B H A A' y₂| ≤
        (2 + K / b₀ + K * (K + H) / b₀ ^ 2) * |y₁ - y₂| := by
  intro y₁ hy₁ y₂ hy₂
  unfold clippedDecoder
  set d₁ : ℝ := max (denomFloor H y₁) (A y₁)
  set d₂ : ℝ := max (denomFloor H y₂) (A y₂)
  have hd₁ : b₀ ≤ d₁ := le_trans (hfloor y₁ hy₁) (le_max_left _ _)
  have hd₂ : b₀ ≤ d₂ := le_trans (hfloor y₂ hy₂) (le_max_left _ _)
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hb₀ hd₁
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hb₀ hd₂
  have hL_diff : |linearEnvelope B y₁ - linearEnvelope B y₂| ≤ 2 * |y₁ - y₂| := by
    unfold linearEnvelope
    calc |(2 * |y₁| + B) - (2 * |y₂| + B)| = |2 * (|y₁| - |y₂|)| := by congr 1; ring
      _ = 2 * |(|y₁| - |y₂|)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |y₁ - y₂| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le y₁ y₂) (by norm_num)
  have hd_diff : |d₂ - d₁| ≤ (K + H) * |y₁ - y₂| := by
    have hmax := abs_max_sub_max_le (denomFloor H y₂) (A y₂) (denomFloor H y₁) (A y₁)
    have hf_lip : |denomFloor H y₂ - denomFloor H y₁| ≤ H * |y₁ - y₂| := by
      rw [abs_sub_comm]
      exact denomFloor_lip hH y₁ y₂
    have hA_d : |A y₂ - A y₁| ≤ K * |y₁ - y₂| := by
      rw [abs_sub_comm]
      exact hA_lip y₁ hy₁ y₂ hy₂
    have hmax_le : max |denomFloor H y₂ - denomFloor H y₁| |A y₂ - A y₁| ≤
        (K + H) * |y₁ - y₂| := by
      apply max_le
      · nlinarith [abs_nonneg (y₁ - y₂)]
      · nlinarith [abs_nonneg (y₁ - y₂)]
    exact le_trans hmax hmax_le
  have hsplit : A' y₁ / d₁ - A' y₂ / d₂ =
      (A' y₁ - A' y₂) / d₂ + A' y₁ * (d₂ - d₁) / (d₁ * d₂) := by
    field_simp [ne_of_gt hd₁_pos, ne_of_gt hd₂_pos]
    ring
  have hterm1 : |(A' y₁ - A' y₂) / d₂| ≤ (K / b₀) * |y₁ - y₂| := by
    rw [abs_div, abs_of_pos hd₂_pos]
    calc |A' y₁ - A' y₂| / d₂
        ≤ (K * |y₁ - y₂|) / d₂ := div_le_div_of_nonneg_right (hA'_lip y₁ hy₁ y₂ hy₂) (le_of_lt hd₂_pos)
      _ ≤ (K * |y₁ - y₂|) / b₀ := div_le_div_of_nonneg_left (mul_nonneg hK (abs_nonneg _)) hb₀ hd₂
      _ = (K / b₀) * |y₁ - y₂| := by rw [mul_div_right_comm]
  have hterm2 : |A' y₁ * (d₂ - d₁) / (d₁ * d₂)| ≤ (K * (K + H) / b₀ ^ 2) * |y₁ - y₂| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
    have hnum : |A' y₁| * |d₂ - d₁| ≤ K * ((K + H) * |y₁ - y₂|) :=
      mul_le_mul (hA'_bound y₁ hy₁) hd_diff (abs_nonneg _) hK
    have hden : b₀ ^ 2 ≤ d₁ * d₂ := by
      rw [sq]
      exact mul_le_mul hd₁ hd₂ (le_of_lt hb₀) (le_of_lt hd₁_pos)
    calc |A' y₁| * |d₂ - d₁| / (d₁ * d₂)
        ≤ (K * ((K + H) * |y₁ - y₂|)) / (d₁ * d₂) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hd₁_pos hd₂_pos))
      _ ≤ (K * ((K + H) * |y₁ - y₂|)) / b₀ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb₀) hden
      _ = (K * (K + H) / b₀ ^ 2) * |y₁ - y₂| := by ring
  have hq : |A' y₁ / d₁ - A' y₂ / d₂| ≤
      (K / b₀ + K * (K + H) / b₀ ^ 2) * |y₁ - y₂| := by
    have htri : |A' y₁ / d₁ - A' y₂ / d₂| ≤
        |(A' y₁ - A' y₂) / d₂| + |A' y₁ * (d₂ - d₁) / (d₁ * d₂)| := by
      rw [hsplit]
      exact abs_add_le _ _
    linarith
  have hclip := clip_lip_both (linearEnvelope B y₁) (linearEnvelope B y₂) (A' y₁ / d₁) (A' y₂ / d₂)
  linarith

/-! ### Section 3: Finite rational table selection & Theorem 2.1 assembly (Sections 2.4 & 2.5) -/

/-- Stage error unit `η(p) = 2^(-p) / 32` from Section 2.3. -/
noncomputable def stageEta (p : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(p : ℤ)) / 32

lemma stageEta_pos (p : ℕ) : 0 < stageEta p := by
  unfold stageEta
  positivity

/-- Minimum table score `v_p = min_{r ∈ rects} s(r)` over a nonempty finite set of rectangles. -/
noncomputable def minTableScore {α : Type*} (rects : Finset α) (hrects : rects.Nonempty)
    (s : α → ℝ) : ℝ :=
  rects.inf' hrects s

/-- Passing rectangles at stage `p`: `s(r) ≤ v_p + 8 η_p`. -/
noncomputable def passingRects {α : Type*} (rects : Finset α) (hrects : rects.Nonempty)
    (s : α → ℝ) (η : ℝ) : Set α :=
  { r | r ∈ rects ∧ s r ≤ minTableScore rects hrects s + 8 * η }

/-- Section 2.4–2.5 abstract finite rational table selection theorem (Theorem 2.1):
Given a finite nonempty set of rectangles `rects`, table score `s`, code value function `M`
whose infimum `J_*` is attained, representative policy cost `J_rep`, and membership `mem`
covering all codes with every rectangle nonempty, if:
  (i)  `|s r - M c| ≤ 4 η` for all `r ∈ rects` and `c` with `mem c r`,
  (ii) `J_rep r ≤ s r + 3 η` for all `r ∈ rects`,
then letting `v := min_{r ∈ rects} s r`:
  1. `|v - J_*| ≤ 4 η` (and for `η = stageEta p`, `|v - J_*| ≤ 2^(-p)`).
  2. Every optimal code `c*` (`M c* = J_*`) passes in every rectangle containing it:
     `s r ≤ v + 8 η`.
  3. Every code `c` in a passing rectangle satisfies `M c ≤ J_* + 16 η`.
  4. Every passing rectangle's representative policy satisfies `J_rep r ≤ J_* + 15 η`
     (and for `η = stageEta p`, `J_rep r ≤ J_* + 2^(-p)`). -/
theorem table_selection_theorem {Code Rect : Type*}
    (rects : Finset Rect) (hrects : rects.Nonempty)
    (s : Rect → ℝ) (J_rep : Rect → ℝ) (M : Code → ℝ) (JStar_val : ℝ)
    (mem : Code → Rect → Prop) (p : ℕ)
    (hinf : ∀ c : Code, JStar_val ≤ M c)
    (hatt : ∃ cStar : Code, M cStar = JStar_val)
    (hcover : ∀ c : Code, ∃ r ∈ rects, mem c r)
    (hrect_ne : ∀ r ∈ rects, ∃ c : Code, mem c r)
    (hs_err : ∀ c r, r ∈ rects → mem c r → |s r - M c| ≤ 4 * stageEta p)
    (hrep_err : ∀ r ∈ rects, J_rep r ≤ s r + 3 * stageEta p) :
    let v := minTableScore rects hrects s
    let η := stageEta p
    (|v - JStar_val| ≤ 4 * η ∧ |v - JStar_val| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧
    (∀ cStar r, M cStar = JStar_val → r ∈ rects → mem cStar r → s r ≤ v + 8 * η) ∧
    (∀ c r, r ∈ rects → s r ≤ v + 8 * η → mem c r → M c ≤ JStar_val + 16 * η) ∧
    (∀ r, r ∈ rects → s r ≤ v + 8 * η →
      J_rep r ≤ JStar_val + 15 * η ∧ J_rep r ≤ JStar_val + (2 : ℝ) ^ (-(p : ℤ))) := by
  intro v η
  have hη_pos : 0 < η := stageEta_pos p
  -- 1. Value error bound: |v - J_*| ≤ 4 η
  have hv_le : v ≤ JStar_val + 4 * η := by
    rcases hatt with ⟨cStar, hcStar⟩
    rcases hcover cStar with ⟨rStar, hrStar, hmemStar⟩
    have hv_r : v ≤ s rStar := Finset.inf'_le s hrStar
    have herr := (abs_le.mp (hs_err cStar rStar hrStar hmemStar)).2
    linarith
  have hv_ge : JStar_val - 4 * η ≤ v := by
    unfold v minTableScore
    rw [Finset.le_inf'_iff]
    intro r hr
    rcases hrect_ne r hr with ⟨c, hmem⟩
    have herr := (abs_le.mp (hs_err c r hr hmem)).1
    have hMc := hinf c
    linarith
  have hv_abs : |v - JStar_val| ≤ 4 * η := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4η_le : 4 * η ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ)) := by positivity
    dsimp [η, stageEta]
    linarith
  have h15η_le : 15 * η ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ)) := by positivity
    dsimp [η, stageEta]
    linarith
  refine ⟨⟨hv_abs, le_trans hv_abs h4η_le⟩, ?_, ?_, ?_⟩
  · -- 2. Every optimal code passes
    intro cStar r hcStar hr hmem
    have herr := (abs_le.mp (hs_err cStar r hr hmem)).2
    linarith
  · -- 3. Every passing code has M c ≤ J_* + 16 η
    intro c r hr hpass hmem
    have herr := (abs_le.mp (hs_err c r hr hmem)).1
    linarith
  · -- 4. Every passing rectangle's representative satisfies J_rep r ≤ J_* + 15 η ≤ J_* + 2^(-p)
    intro r hr hpass
    have hrep := hrep_err r hr
    have h15 : J_rep r ≤ JStar_val + 15 * η := by linarith
    exact ⟨h15, by linarith⟩

/-- Theorem 2.1 exact value series assembly:
connecting the per-stage finite rational table selection bounds to `valueSeries_tsum_eq`
and `valueSeries_summable_abs` from `Witsenhausen.ValueSeries`. -/
theorem table_selection_valueSeries_tsum_eq {Code : Type*}
    {Rect : ℕ → Type*}
    (rects : ∀ p, Finset (Rect p)) (hrects : ∀ p, (rects p).Nonempty)
    (s : ∀ p, Rect p → ℝ) (J_rep : ∀ p, Rect p → ℝ) (M : Code → ℝ) (JStar_val : ℝ)
    (mem : ∀ p, Code → Rect p → Prop)
    (hinf : ∀ c : Code, JStar_val ≤ M c)
    (hatt : ∃ cStar : Code, M cStar = JStar_val)
    (hcover : ∀ p, 1 ≤ p → ∀ c : Code, ∃ r ∈ rects p, mem p c r)
    (hrect_ne : ∀ p, 1 ≤ p → ∀ r ∈ rects p, ∃ c : Code, mem p c r)
    (hs_err : ∀ p, 1 ≤ p → ∀ c r, r ∈ rects p → mem p c r → |s p r - M c| ≤ 4 * stageEta p)
    (hrep_err : ∀ p, 1 ≤ p → ∀ r ∈ rects p, J_rep p r ≤ s p r + 3 * stageEta p) :
    let v : ℕ → ℝ := fun p => minTableScore (rects p) (hrects p) (s p)
    Summable (fun p : ℕ => |v (p + 2) - v (p + 1)|) ∧
      v 1 + ∑' p : ℕ, (v (p + 2) - v (p + 1)) = JStar_val := by
  intro v
  have hv : ∀ p, 1 ≤ p → |v p - JStar_val| ≤ (2 : ℝ) ^ (-(p : ℤ)) := fun p hp =>
    (table_selection_theorem (rects p) (hrects p) (s p) (J_rep p) M JStar_val (mem p) p
      hinf hatt (hcover p hp) (hrect_ne p hp) (hs_err p hp) (hrep_err p hp)).1.2
  exact ⟨valueSeries_summable_abs hv, valueSeries_tsum_eq hv⟩

end Witsenhausen
