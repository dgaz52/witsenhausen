module

public import Witsenhausen.ChainRounding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A one-sided curvature bound for a binary Gaussian link

Center the observation at the midpoint of the two states. Its normalized
loss integrand is a Gaussian factor times a hyperbolic secant. A quadratic
majorant for its second derivative has expectation one under the standard
Gaussian. This direct estimate does not require a Fourier representation.
-/

open MeasureTheory Real Filter Topology
namespace Witsenhausen.ChainCertificate.Binary
noncomputable section

private theorem exponential_lower {s : ℝ} (hs : 0 ≤ s) :
    1+s+s^2/2+s^3/6+s^4/24 ≤ exp s := by
  have hh := Real.sum_le_exp_of_nonneg hs 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  exact hh

private theorem envelope_large {s : ℝ} (hs : 1/7 ≤ s) :
    max (1-5*s+2*s^2) 0 + |1-s| * (s+1/2)+s ≤ exp s := by
  have h := exponential_lower (show 0 ≤ s by linarith)
  rcases le_total s 1 with h1|h1
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-s)]
    rcases le_total 0 (1-5*s+2*s^2) with ha|ha
    · rw [max_eq_left ha]
      nlinarith [add_one_le_exp s, mul_nonneg (show 0 ≤ s-1/7 by linarith)
        (show 0 ≤ 1-s by linarith)]
    · rw [max_eq_right ha]
      nlinarith [add_one_le_exp s,sq_nonneg (s-1/4)]
  · rw [abs_of_nonpos (by linarith : 1-s ≤ 0)]
    rcases le_total 0 (1-5*s+2*s^2) with ha|ha
    · rw [max_eq_left ha]
      have he : 0 ≤ s^3 - 27*s + 54 := by
        nlinarith [mul_nonneg (sq_nonneg (s-3)) (show 0 ≤ s+6 by linarith)]
      have hf : 0 ≤ s^2/6 - 11*s/8 + 13/4 := by nlinarith [sq_nonneg (8*s-33)]
      nlinarith [mul_nonneg (show 0 ≤ s by linarith) he,
        mul_nonneg (show 0 ≤ s by linarith) hf]
    · rw [max_eq_right ha]
      have he : 0 ≤ s^2 - 3*s + 3 := by nlinarith [sq_nonneg (2*s-3)]
      nlinarith [mul_nonneg (show 0 ≤ s by linarith) he,sq_nonneg (s^2)]

private theorem envelope_small {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/7) :
    ((1-5*s+2*s^2)^2+1)/2 + (4*s*(1-s)^2+s) ≤ exp s := by
  have h1 : 0 ≤ s^3 := by positivity
  have h2 : 0 ≤ s^3*(1/7-s) := mul_nonneg h1 (by linarith)
  have h3 : 0 ≤ s*(1/7-s) := mul_nonneg hs (by linarith)
  nlinarith [add_one_le_exp s]

def curvature (t z q r : ℝ) :=
  let s := t^2/8
  exp (-s) * ((1-5*s+2*s^2)*q - (1-s)*t*z*(q*r) + s*z^2*(q*(1-2*q^2)))

theorem curvature_majorant (t : ℝ) :
    ∃ b : ℝ, ∀ z q r : ℝ, 0 ≤ q → q^2+r^2 = 1 →
      curvature t z q r ≤ 1 + b*(z^2-1) := by
  let s := t^2/8
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : t^2 = 8*s := by unfold s; ring
  let a := 1-5*s+2*s^2
  suffices ∃ b : ℝ, ∀ z q r : ℝ, 0 ≤ q → q^2+r^2 = 1 →
      a*q - (1-s)*t*z*(q*r) ≤ exp s - b + (b-s)*z^2 by
    obtain ⟨b,hb⟩ := this
    refine ⟨b/exp s,?_⟩
    intro z q r hq e
    have hqr : q ≤ 1 := by nlinarith [sq_nonneg r]
    have hu : q*(1-2*q^2) ≤ 1 := by nlinarith [mul_nonneg hq (sq_nonneg q)]
    change exp (-s) * (a*q - (1-s)*t*z*(q*r) + s*z^2*(q*(1-2*q^2))) ≤ _
    rw [exp_neg]
    have hp := exp_pos s
    field_simp
    linarith [hb z q r hq e, mul_le_mul_of_nonneg_left hu (mul_nonneg hs (sq_nonneg z))]
  rcases le_total s (1/7) with hu|hu
  · refine ⟨4*s*(1-s)^2+s,?_⟩
    intro z q r _ he
    have hn : q^2 + (q*r)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-q^2 by nlinarith [sq_nonneg r])]
    have hm : ((1-s)*t*z)^2 = 8*s*(1-s)^2*z^2 := by rw [mul_pow,mul_pow,ht]; ring
    have hl : (a^2+1)/2 + (4*s*(1-s)^2+s) ≤ exp s := envelope_small hs hu
    linarith only [hn,hl,hm,sq_nonneg (a-q),sq_nonneg ((1-s)*t*z+q*r)]
  · refine ⟨|1-s| * (s+1/2)/2+s,?_⟩
    intro z q r hq he
    have h1 : q ≤ 1 := by nlinarith [sq_nonneg r]
    have h2 : |q*r| ≤ 1/2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (q+r)],by nlinarith [sq_nonneg (q-r)]⟩
    have h3 : |t| ≤ 2*s+1 := by nlinarith [sq_abs t,sq_nonneg (2*s-1)]
    have h4 : |z| ≤ (z^2+1)/2 := by nlinarith [sq_abs z,sq_nonneg (|z|-1)]
    have h5 : a*q ≤ max a 0 := by
      rcases le_total 0 a with ha|ha
      · exact (mul_le_of_le_one_right ha h1).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg ha hq).trans (le_max_right _ _)
    have hl : max a 0 + |1-s| * (s+1/2)+s ≤ exp s := envelope_large hu
    have h6 : -((1-s)*t*z*(q*r)) ≤ |1-s| * (2*s+1)*((z^2+1)/2)*(1/2) := by
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_mul,abs_mul]
      gcongr
    linarith only [hl,h5,h6]

def q (x : ℝ) := 1 / cosh x
def r (x : ℝ) := sinh x / cosh x

theorem qr_unit (x : ℝ) : (q x)^2 + (r x)^2 = 1 := by
  have hp := cosh_pos x
  unfold q r
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

theorem q_pos (x : ℝ) : 0 < q x := one_div_pos.mpr (cosh_pos x)

private theorem q_deriv (x : ℝ) : HasDerivAt q (-q x * r x) x := by
  have hp := cosh_pos x
  have h := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cosh x) hp.ne'
  convert h using 1
  · rfl
  unfold q r
  field_simp
  ring

private theorem r_deriv (x : ℝ) : HasDerivAt r (q x ^ 2) x := by
  have hp := cosh_pos x
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hp.ne'
  convert h using 1
  · rfl
  unfold q
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq x]

def arg (l t z : ℝ) := l+t*z/2

def kernel (l t z : ℝ) := t^2/2 * exp (-(t^2/8)) * q (arg l t z)

def slope (l t z : ℝ) :=
  exp (-(t^2/8)) * (t*(1-t^2/8)*q (arg l t z) - t^2/4*z*(q (arg l t z)*r (arg l t z)))

def second (l t z : ℝ) := curvature t z (q (arg l t z)) (r (arg l t z))

private theorem arg_deriv (l t z : ℝ) :
    HasDerivAt (fun t => arg l t z) (z/2) t := by
  simpa only [arg,one_mul] using ((((hasDerivAt_id' t).mul_const z).div_const 2).const_add l)

theorem kernel_deriv (l t z : ℝ) : HasDerivAt (fun t => kernel l t z) (slope l t z) t := by
  have h := (hasDerivAt_id' t).pow 2
  have hd := ((h.div_const 2).mul ((h.div_const 8).neg.exp)).mul
    ((q_deriv _).comp t (arg_deriv l t z))
  convert hd using 1
  · rfl
  simp only [slope,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Function.comp_apply]
  ring

theorem slope_deriv (l t z : ℝ) : HasDerivAt (fun t => slope l t z) (second l t z) t := by
  have hi := hasDerivAt_id' t
  have h := hi.pow 2
  have hq := (q_deriv _).comp t (arg_deriv l t z)
  have hr := (r_deriv _).comp t (arg_deriv l t z)
  have hd := ((h.div_const 8).neg.exp).mul
    (((hi.mul ((h.div_const 8).const_sub 1)).mul hq).sub
      (((h.div_const 4).mul_const z).mul (hq.mul hr)))
  convert hd using 1
  · rfl
  simp only [second,curvature,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,
    Pi.pow_apply,Function.comp_apply]
  have he := qr_unit (arg l t z)
  linear_combination -exp (-(t^2/8)) * t^2 / 8 * z^2 * q (arg l t z) * he

private theorem unit_bounds (x : ℝ) :
    |q x| ≤ 1 ∧ |q x*r x| ≤ 1 ∧ |q x*(1-2*q x^2)| ≤ 1 := by
  have h := qr_unit x
  have hq : |q x| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (r x)],by nlinarith [sq_nonneg (r x)]⟩
  have hr : |r x| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (q x)],by nlinarith [sq_nonneg (q x)]⟩
  have hs : |1-2*q x^2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (r x)],by nlinarith⟩
  rw [abs_mul,abs_mul]
  exact ⟨hq,(mul_le_of_le_one_right (abs_nonneg _) hr).trans hq,(mul_le_of_le_one_right (abs_nonneg _) hs).trans hq⟩

private def major (T z : ℝ) :=
  let S := T^2/8
  (1+5*S+2*S^2) + (1+S)*T*|z| + S*z^2

private def minor (T z : ℝ) := T*(1+T^2/8) + T^2/4*|z|

private theorem estimates (l t z T : ℝ) (ht : |t| ≤ T) :
    ‖kernel l t z‖ ≤ T^2/2 ∧ ‖slope l t z‖ ≤ minor T z ∧
    ‖second l t z‖ ≤ major T z := by
  let S := T^2/8
  let s := t^2/8
  have ht0 := (abs_nonneg t).trans ht
  have hs : 0 ≤ s := by unfold s; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have ht2 : t^2 ≤ T^2 := by nlinarith [sq_abs t,pow_le_pow_left₀ (abs_nonneg _) ht 2]
  have hs' : s ≤ S := by unfold s S; linarith
  have he : |exp (-s)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]; linarith
  have h1 : |1-s| ≤ 1+S := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |1-5*s+2*s^2| ≤ 1+5*S+2*S^2 :=
    abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨ha,hb,hc⟩ := unit_bounds (arg l t z)
  constructor
  · unfold kernel
    rw [norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
    calc
      _ ≤ T^2/2 * 1 * 1 := by gcongr
      _ = _ := by ring
  constructor
  · unfold slope minor
    rw [norm_eq_abs,abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) he)
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/4)]
    calc
      _ ≤ T*(1+T^2/8)*1 + T^2/4*|z| * 1 := by gcongr
      _ = _ := by ring
  · unfold second curvature major
    dsimp only
    rw [norm_eq_abs,abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) he)
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_mul,abs_mul,abs_mul]
      calc
        _ ≤ (1+5*S+2*S^2)*1 + (1+S)*T*|z| * 1 := by gcongr
        _ = _ := by simp [S]
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/8*z^2)]
      exact (mul_le_of_le_one_right (by positivity) hc).trans
        (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))

private theorem major_int (T : ℝ) : Integrable (major T) stdGauss := by
  have h := ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    integrable_sq_stdGauss).integrable (by norm_num)
  exact ((integrable_const _).add (h.abs.const_mul _)).add (integrable_sq_stdGauss.const_mul _)

private theorem minor_int (T : ℝ) : Integrable (minor T) stdGauss := by
  have h := ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    integrable_sq_stdGauss).integrable (by norm_num)
  exact (integrable_const _).add (h.abs.const_mul _)

def mean (l t : ℝ) := ∫ z, kernel l t z ∂stdGauss
def meanSlope (l t : ℝ) := ∫ z, slope l t z ∂stdGauss

theorem mean_derivatives (l t : ℝ) :
    HasDerivAt (mean l) (meanSlope l t) t ∧
    ∃ d ≤ 1, HasDerivAt (meanSlope l) d t := by
  let T := |t|+1
  have ht : |t| < T := by unfold T; linarith
  have hn : {s : ℝ | |s| < T} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun x => (q_deriv x).continuousAt
  have hr : Continuous r := continuous_iff_continuousAt.mpr fun x => (r_deriv x).continuousAt
  have hk (s) : AEStronglyMeasurable (kernel l s) stdGauss := by unfold kernel arg; fun_prop
  have hf (s) : AEStronglyMeasurable (slope l s) stdGauss := by unfold slope arg; fun_prop
  have hg (s) : AEStronglyMeasurable (second l s) stdGauss := by unfold second curvature arg; fun_prop
  have hi := (integrable_const _).mono' (hk t) (Eventually.of_forall fun z =>
    (estimates l t z T ht.le).1)
  obtain ⟨hi',hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall hk) hi (hf t)
    (Eventually.of_forall fun z s hs => (estimates l s z T (le_of_lt hs)).2.1)
    (minor_int T) (Eventually.of_forall fun z s _ => kernel_deriv l s z)
  obtain ⟨hi'',hd'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall hf) hi' (hg t)
    (Eventually.of_forall fun z s hs => (estimates l s z T (le_of_lt hs)).2.2)
    (major_int T) (Eventually.of_forall fun z s _ => slope_deriv l s z)
  refine ⟨hd,_,?_,hd'⟩
  obtain ⟨b,hb⟩ := curvature_majorant t
  have h2 : Integrable (fun z : ℝ => z^2 - 1) stdGauss :=
    integrable_sq_stdGauss.sub (integrable_const _)
  have h : (∫ z, second l t z ∂stdGauss) ≤ ∫ z, 1 + b*(z^2 - 1) ∂stdGauss :=
    integral_mono hi'' ((integrable_const _).add (h2.const_mul b))
      (fun z => hb z _ _ (q_pos _).le (qr_unit _))
  rw [integral_add (integrable_const _) (h2.const_mul b), integral_const_mul,
    integral_sub integrable_sq_stdGauss (integrable_const _), integral_sq_stdGauss] at h
  simpa using h

theorem mean_tangent (l x y : ℝ) :
    mean l y ≤ mean l x + meanSlope l x * (y-x) + (y-x)^2/2 := by
  let f := fun t => mean l t - t^2/2
  let g := fun t => meanSlope l t - t
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hd := (mean_derivatives l t).1.sub (((hasDerivAt_id' t).pow 2).div_const 2)
    convert hd using 1
    unfold g
    ring
  have hg (t : ℝ) : ∃ a ≤ 0, HasDerivAt g a t := by
    obtain ⟨d,hd,h⟩ := (mean_derivatives l t).2
    exact ⟨d-1,by linarith,h.sub (hasDerivAt_id' t)⟩
  have hm : Antitone g := by
    apply antitone_of_deriv_nonpos
    · intro t
      obtain ⟨_,_,h⟩ := hg t
      exact h.differentiableAt
    · intro t
      obtain ⟨_,ha,h⟩ := hg t
      rwa [h.deriv]
  have he (a b : ℝ) (hab : a < b) : ∃ t ∈ Set.Ioo a b, g t * (b-a) = f b - f a := by
    have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
    obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope f hab hd.continuous.continuousOn hd.differentiableOn
    rw [(hf t).deriv] at h
    exact ⟨t,ht,(eq_div_iff (sub_pos.mpr hab).ne').mp h⟩
  have ht : f y - f x ≤ g x * (y-x) := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨t,ht,e⟩ := he x y h
      exact e.symm.le.trans (mul_le_mul_of_nonneg_right (hm ht.1.le) (sub_pos.mpr h).le)
    · simp [h]
    · obtain ⟨t,ht,e⟩ := he y x h
      linarith [mul_le_mul_of_nonneg_right (hm ht.2.le) (sub_pos.mpr h).le]
  unfold f g at ht
  linarith

end
end Witsenhausen.ChainCertificate.Binary
