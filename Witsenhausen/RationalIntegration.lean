module
public import Witsenhausen.GaussianPolynomial
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

namespace RationalIntegration

open Polynomial

/-! Rational evaluation of polynomial intervals and rectangles. The
outer variable is x. Coefficients of the y-polynomial are polynomials
in x. -/

noncomputable def primitiveSum {R : Type*} [CommRing R] (A : ℚ →+* R)
    (P : R[X]) (a b : ℚ) : R :=
  ∑ i ∈ P.support, P.coeff i * A ((b^(i+1)-a^(i+1)) / (i+1))

theorem primitiveSum_eq {R : Type*} [CommRing R] (A : ℚ →+* R)
    (P : R[X]) (a b : ℚ) (E : R →+* ℝ) (h : ∀ q : ℚ, E (A q) = q) :
    E (primitiveSum A P a b) = ∫ x in (a:ℝ)..(b:ℝ), eval₂RingHom E x P := by
  unfold primitiveSum
  rw [map_sum]
  have hi (i : ℕ) (_hi : i ∈ P.support) :
      IntervalIntegrable (fun x => E (P.coeff i) * x^i) volume (a:ℝ) (b:ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he (x : ℝ) : eval₂RingHom E x P = ∑ i ∈ P.support, E (P.coeff i) * x^i := by
    change eval₂ E x P = _
    rw [eval₂_eq_sum, Polynomial.sum]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,h, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  rfl

noncomputable def ev (x : ℝ) : ℚ[X] →+* ℝ := eval₂RingHom (Rat.castHom ℝ) x

noncomputable def ev₂ (x y : ℝ) : ℚ[X][X] →+* ℝ := eval₂RingHom (ev x) y

@[simp] lemma ev_C (x : ℝ) (q : ℚ) : ev x (C q) = (q:ℝ) := eval₂_C _ _

@[simp] lemma ev_X (x : ℝ) : ev x X = x := eval₂_X _ _

@[simp] lemma ev₂_C (x y : ℝ) (P : ℚ[X]) : ev₂ x y (C P) = ev x P := eval₂_C _ _

@[simp] lemma ev₂_X (x y : ℝ) : ev₂ x y X = y := eval₂_X _ _

noncomputable def interval (P : ℚ[X]) (a b : ℚ) : ℚ := primitiveSum (RingHom.id ℚ) P a b

noncomputable def rectangle (P : ℚ[X][X]) (a b c d : ℚ) : ℚ :=
  interval (primitiveSum C P c d) a b

theorem interval_eq (P : ℚ[X]) (a b : ℚ) :
    (interval P a b : ℝ) = ∫ x in (a:ℝ)..(b:ℝ), ev x P :=
  primitiveSum_eq _ _ _ _ (Rat.castHom ℝ) (fun _ => rfl)

theorem rectangle_eq (P : ℚ[X][X]) (a b c d : ℚ) :
    (rectangle P a b c d : ℝ) =
      ∫ x in (a:ℝ)..(b:ℝ), ∫ y in (c:ℝ)..(d:ℝ), ev₂ x y P := by
  unfold rectangle
  rw [interval_eq]
  simp_rw [primitiveSum_eq C P c d (ev _) (ev_C _)]
  rfl

noncomputable def density {R : Type*} [CommRing R] (A : ℚ →+* R) (v : R) :=
  A (398942280401433/10^15) *
    ∑ i ∈ Finset.range 201, (-(v^2)*A (1/2))^i * A (1/(i.factorial:ℚ))

theorem density_eq {R : Type*} [CommRing R] (A : ℚ →+* R) (v : R)
    (E : R →+* ℝ) (h : ∀ q : ℚ, E (A q) = q) :
    E (density A v) = normalMajor (E v) := by
  unfold density normalMajor expSum
  rw [map_mul,h,map_sum]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_pow,map_mul,map_neg,map_pow,h,h]
    push_cast
    ring

noncomputable def sourcePoly : ℚ[X] := density C (X*C (1/5)) * C (1/5)

noncomputable def firstPoly (F : ℚ[X]) := sourcePoly * (C (1/25) * (F-X)^2)

noncomputable def secondPoly (F : ℚ[X]) (G : ℚ[X][X]) :=
  C sourcePoly * (density (C.comp C) (X - C F) * (C F-G)^2)

theorem sourcePoly_eval (x : ℝ) : ev x sourcePoly = normalMajor (x/5)/5 := by
  rw [sourcePoly,map_mul,density_eq C _ (ev x) (ev_C x),map_mul,ev_X,ev_C]
  push_cast
  rw [show x * ((1:ℝ)/5) = x/5 by ring]
  ring

theorem sourcePoly_upper (x : ℝ) : sourceDensity x ≤ ev x sourcePoly := by
  rw [sourcePoly_eval]
  exact div_le_div_of_nonneg_right (density_upper _) (by norm_num)

theorem firstPoly_eval (F : ℚ[X]) (x : ℝ) :
    ev x (firstPoly F) = ev x sourcePoly * (1/25 * (ev x F-x)^2) := by
  unfold firstPoly
  simp [map_mul,map_pow,map_sub,ev_X,ev_C]

theorem secondPoly_eval (F : ℚ[X]) (G : ℚ[X][X]) (x y : ℝ) :
    ev₂ x y (secondPoly F G) =
      ev x sourcePoly * (normalMajor (y-ev x F) * (ev x F-ev₂ x y G)^2) := by
  unfold secondPoly
  have h (q : ℚ) : ev₂ x y ((C.comp C) q) = q := by simp
  rw [map_mul,ev₂_C,map_mul,density_eq _ _ _ h,map_sub,ev₂_X,ev₂_C,map_pow,map_sub,ev₂_C]


private lemma continuous_ev (P : ℚ[X]) : Continuous (fun x => ev x P) :=
  P.continuous_eval₂ _

private lemma continuous_ev₂ (P : ℚ[X][X]) (x : ℝ) :
    Continuous (fun y => ev₂ x y P) :=
  P.continuous_eval₂ _

theorem first_upper (a b : ℚ) (hab : (a:ℝ) ≤ b) (F : ℚ[X])
    (f : ℝ → ℝ) (hf : ∀ x ∈ Ioo (a:ℝ) b, f x = ev x F) :
    (∫ x in Ioo (a:ℝ) b, sourceDensity x * effort f x) ≤ (interval (firstPoly F) a b : ℝ) := by
  rw [interval_eq, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine integral_mono_of_nonneg ?_
    ((continuous_ev (firstPoly F)).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  · refine ae_of_all _ fun x => mul_nonneg
      (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num)) ?_
    unfold effort
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [firstPoly_eval, effort, hf x hx]
    exact mul_le_mul_of_nonneg_right (sourcePoly_upper x) (by positivity)

theorem second_upper (a b c d : ℚ) (hab : (a:ℝ) ≤ b) (hcd : (c:ℝ) ≤ d)
    (F : ℚ[X]) (G : ℚ[X][X]) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ Ioo (a:ℝ) b, f x = ev x F)
    (hg : ∀ x ∈ Ioo (a:ℝ) b, ∀ y ∈ Ioo (c:ℝ) d, g y = ev₂ x y G) :
    (∫ x in Ioo (a:ℝ) b, sourceDensity x *
      ∫ y in Ioo (c:ℝ) d, gaussianPDFReal 0 1 (y-f x) * (f x-g y)^2) ≤
      (rectangle (secondPoly F G) a b c d : ℝ) := by
  unfold rectangle
  rw [interval_eq, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine integral_mono_of_nonneg ?_
    ((continuous_ev _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  · exact ae_of_all _ fun x => mul_nonneg
      (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num))
      (integral_nonneg fun _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [primitiveSum_eq C _ c d (ev x) (ev_C x), intervalIntegral.integral_of_le hcd,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_
      ((continuous_ev₂ (secondPoly F G) x).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
    · exact ae_of_all _ fun y => mul_nonneg
        (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num))
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      change _ ≤ ev₂ x y (secondPoly F G)
      rw [secondPoly_eval, hf x hx, hg x hx y hy]
      exact mul_le_mul (sourcePoly_upper x)
        (mul_le_mul_of_nonneg_right (density_upper _) (sq_nonneg _))
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
        ((div_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num : (0:ℝ) ≤ 5)).trans
          (sourcePoly_upper x))

end RationalIntegration
end UpperCertificate
end Witsenhausen

