module

public import Witsenhausen.BinaryCurvature
public import Witsenhausen.RoundedChain

@[expose] public section

/-!
# Rounding the neighboring Gaussian interaction

Translate to the midpoint of a binary link, factor out the geometric
mean of its two weighted densities, then apply the integrated curvature
bound. Only an upper estimate is needed for the rounding bias.
-/

open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate
noncomputable section

def binaryDensity (a b t y : ℝ) :=
  coeff (a * gaussianPDFReal 0 1 y) 0 (b * gaussianPDFReal 0 1 (y-t)) * t^2

def binaryLoss (a b t : ℝ) := ∫ y, binaryDensity a b t y

def logRatio (a b : ℝ) := log (b / √(a*b))

private theorem translate_normal (z t : ℝ) :
    gaussianPDFReal 0 1 (t/2+z) =
      gaussianPDFReal 0 1 z * exp (-(t^2/8)) * exp (-(t*z/2)) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

private theorem centered_coeff (D x : ℝ) (hp : 0 < D) :
    coeff (D*exp (-x)) 0 (D*exp x) = D/2 * Binary.q x := by
  unfold coeff Binary.q
  rw [cosh_eq,add_zero,← mul_add,add_comm (exp (-x))]
  have h := exp_pos x
  have h' := exp_pos (-x)
  have h1 : 0 < exp x + exp (-x) := by positivity
  field_simp
  rw [← exp_add]
  simp

theorem binary_midpoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t z : ℝ) :
    binaryDensity a b t (t/2+z) =
      √(a*b) * (gaussianPDFReal 0 1 z * Binary.kernel (logRatio a b) t z) := by
  let w := √(a*b)
  let D := w * gaussianPDFReal 0 1 z * exp (-(t^2/8))
  let x := Binary.arg (logRatio a b) t z
  have hp : 0 < w := by unfold w; positivity
  have hd : 0 < D := mul_pos (mul_pos hp (gaussianPDFReal_pos _ _ _ one_ne_zero)) (exp_pos _)
  have hl : w * exp (-logRatio a b) = a := by
    change w * exp (-log (b/w)) = a
    rw [exp_neg, exp_log (by positivity : 0 < b/w)]
    have hw : w^2 = a*b := Real.sq_sqrt (by positivity)
    field_simp
    linarith
  have hr : w * exp (logRatio a b) = b := by
    change w * exp (log (b/w)) = b
    rw [exp_log (by positivity : 0 < b/w),mul_div_cancel₀ _ hp.ne']
  have hA : a * gaussianPDFReal 0 1 (t/2+z) = D * exp (-x) := by
    unfold x Binary.arg D
    rw [translate_normal,neg_add,exp_add]
    conv_lhs => rw [← hl]
    ring
  have hB : b * gaussianPDFReal 0 1 (t/2+z-t) = D * exp x := by
    unfold x Binary.arg D
    rw [show t/2+z-t = -t/2+z by ring,translate_normal,neg_sq,
      show -(-t*z/2) = t*z/2 by ring, exp_add]
    conv_lhs => rw [← hr]
    ring
  unfold binaryDensity
  rw [hA,hB,centered_coeff D x hd]
  unfold D w x Binary.kernel
  ring

theorem binaryLoss_eq_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    binaryLoss a b t = √(a*b) * Binary.mean (logRatio a b) t := by
  unfold binaryLoss Binary.mean stdGauss
  rw [← integral_add_left_eq_self (μ := volume) (binaryDensity a b t) (t/2),
    integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (binary_midpoint ha hb t))

theorem binaryLoss_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    binaryLoss a b y ≤ binaryLoss a b x +
      √(a*b) * Binary.meanSlope (logRatio a b) x * (y-x) + √(a*b)/2*(y-x)^2 := by
  rw [binaryLoss_eq_mean ha hb,binaryLoss_eq_mean ha hb]
  linarith only [mul_le_mul_of_nonneg_left (Binary.mean_tangent (logRatio a b) x y)
    (Real.sqrt_nonneg (a*b))]

/-- The sharp common-shift allowance for a genuine binary Gaussian loss. -/
theorem binaryLoss_rounding {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (n : ℕ) (u v : ℝ) :
    (∫ z, binaryLoss a b (roundedGap h n u v z) ∂phase) ≤
      binaryLoss a b (n*h+v-u) + √(a*b)*h^2/8 :=
  binary_rounding hh n u v (binaryLoss a b) _ _ (Real.sqrt_nonneg _)
    (fun y _ => binaryLoss_tangent ha hb _ y)

theorem binaryLoss_eq_link (w s : ℕ → ℝ) (i : ℕ) :
    binaryLoss (w i) (w (i+1)) (gap s i) =
      ∫ y, coeff (likelihood w s y i) 0 (likelihood w s y (i+1)) * gap s i ^ 2 := by
  unfold binaryLoss
  rw [← integral_add_left_eq_self (μ := volume)
    (binaryDensity (w i) (w (i+1)) (gap s i)) (-s i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [binaryDensity,likelihood,gap]
  rw [show -s i + y - (s (i+1)-s i) = y - s (i+1) by ring,
    show -s i+y = y-s i by ring]

theorem binaryLoss_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ binaryLoss a b t := by
  refine integral_nonneg fun y => ?_
  have ha' := gaussianPDFReal_nonneg 0 1 y
  have hb' := gaussianPDFReal_nonneg 0 1 (y-t)
  unfold binaryDensity coeff
  positivity

theorem link_weights {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    ∑ i ∈ Finset.range n, √(w i * w (i+1)) ≤ ∑ i ∈ Finset.range (n+1), w i := by
  suffices 2 * (∑ i ∈ Finset.range n, √(w i * w (i+1))) + w 0 + w n ≤
      2 * ∑ i ∈ Finset.range (n+1), w i by linarith [hw 0,hw n]
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have hm : 2*√(w n*w (n+1)) ≤ w n + w (n+1) := by
      rw [Real.sqrt_mul (hw n)]
      nlinarith [sq_nonneg (√(w n)-√(w (n+1))), Real.sq_sqrt (hw n), Real.sq_sqrt (hw (n+1))]
    rw [Finset.sum_range_succ,Finset.sum_range_succ _ (n+1)]
    linarith

def roundedBinary (r : ℝ) (s : ℕ → ℝ) (z : ℝ) :=
  ∑ i ∈ Finset.range 18, binaryLoss (weight r i) (weight r (i+1))
    (roundedGap (1/80) 203 (displacements s i) (displacements s (i+1)) z)

theorem roundedBinary_int (r : ℝ) (s : ℕ → ℝ) :
    Integrable (roundedBinary r s) phase := by
  apply integrable_finsetSum
  intro i _
  exact (gap_law (by norm_num : (0:ℝ)<1/80) _ _ _).integrable_comp (by norm_num) _

/-- Summing the expectations over all eighteen links needs no independence
of their rounding errors. -/
theorem roundedBinary_bound (r : ℝ) (s : ℕ → ℝ) :
    (∫ z, roundedBinary r s z ∂phase) ≤
      (∑ i ∈ Finset.range 19, weight r i * ((1/80)^2/8)) +
      ∑ i ∈ Finset.range 18, binaryLoss (weight r i) (weight r (i+1)) (gap s i) := by
  unfold roundedBinary
  rw [integral_finsetSum]
  · have hw (i : ℕ) : 0 < weight r i := exp_pos _
    have h := mul_le_mul_of_nonneg_right (link_weights (w := weight r) (fun i => (hw i).le) 18)
      (by norm_num : (0:ℝ) ≤ (1/80)^2/8)
    rw [Finset.sum_mul,Finset.sum_mul] at h
    refine le_trans ?_ (add_le_add h le_rfl)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : (↑(203:ℕ):ℝ)*(1/80) + displacements s (i+1) - displacements s i = gap s i := by
      unfold displacements source gap
      push_cast
      ring
    have hb := binaryLoss_rounding (hw i) (hw (i+1)) (by norm_num : (0:ℝ)<1/80)
      203 (displacements s i) (displacements s (i+1))
    rw [he] at hb
    exact hb.trans_eq (by ring)
  · intro i _
    exact (gap_law (by norm_num : (0:ℝ)<1/80) _ _ _).integrable_comp (by norm_num) _

end
end Witsenhausen.ChainCertificate
