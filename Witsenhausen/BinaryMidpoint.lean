module

public import Witsenhausen.BinaryLink
public import Witsenhausen.PhaseIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Midpoint lower sums for Gaussian binary interactions

Products at opposite offsets cancel the linear Gaussian exponent.
The remaining hyperbolic cosine factor is bounded by a Gaussian
exponential. Integrating the resulting quadratic bound over a cell
gives the midpoint correction with denominator 24.
-/

open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate
noncomputable section

theorem binaryDensity_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t y : ℝ) :
    0 ≤ binaryDensity a b t y := by
  have h := gaussianPDFReal_nonneg 0 1 y
  have h' := gaussianPDFReal_nonneg 0 1 (y-t)
  unfold binaryDensity coeff
  positivity

theorem binaryDensity_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Continuous (binaryDensity a b t) := by
  have h : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  unfold binaryDensity coeff
  apply Continuous.mul
  · apply Continuous.div
    · fun_prop
    · fun_prop
    · intro y
      have h1 := gaussianPDFReal_pos 0 1 y one_ne_zero
      have h2 := gaussianPDFReal_pos 0 1 (y-t) one_ne_zero
      positivity
  · fun_prop

theorem binaryDensity_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Integrable (binaryDensity a b t) := by
  refine (((integrable_gaussianPDFReal 0 1).const_mul a).mul_const (t^2)).mono'
    (binaryDensity_continuous ha hb t).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_of_nonneg (binaryDensity_nonneg ha hb t y)]
  have h1 := gaussianPDFReal_pos 0 1 y one_ne_zero
  have h2 := gaussianPDFReal_pos 0 1 (y-t) one_ne_zero
  unfold binaryDensity coeff
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_pos ha h1]) (by positivity)

private def factor (a b t : ℝ) :=
  √(a*b) * (√(2*π))⁻¹ * (t^2/2) * exp (-(t^2/8))

private theorem cancel_cosh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t y : ℝ) :
    binaryDensity a b t (t/2+y) * cosh (logRatio a b + t*y/2) =
      factor a b t * exp (-y^2/2) := by
  rw [binary_midpoint ha hb]
  unfold factor Binary.kernel Binary.q Binary.arg
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  have hp := cosh_pos (logRatio a b + t*y/2)
  field_simp

private theorem cosh_product (l v : ℝ) :
    cosh (l+v) * cosh (l-v) ≤ cosh l ^ 2 * exp (v^2) := by
  rw [cosh_add,cosh_sub]
  have h : cosh v ^ 2 ≤ exp (v^2) := by
    calc
      _ ≤ exp (v^2/2)^2 := pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq v) _
      _ = _ := by rw [sq,← exp_add,add_halves]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (cosh l)),sq_nonneg (sinh l*sinh v)]

private theorem pair_aux {P Q M l v x : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hm : 0 ≤ M)
    (he : (P*cosh (l+v))*(Q*cosh (l-v)) = (M*cosh l)^2*exp (-x^2)) :
    2*M*(1 - (x^2+v^2)/2) ≤ P+Q := by
  let e := -(x^2+v^2)/2
  have hu : (M*exp e)^2 ≤ P*Q := by
    apply le_of_mul_le_mul_right _ (show 0 < (cosh l)^2 * exp (v^2) by
      have := cosh_pos l; positivity)
    calc
      _ = (M*cosh l)^2*exp (-x^2) := by
        rw [mul_pow,mul_pow,show exp e ^ 2 = exp (2*e) by rw [sq,← exp_add,two_mul]]
        rw [show -x^2 = 2*e + v^2 by unfold e; ring,exp_add]
        ring
      _ = _ := he.symm
      _ = P*Q*(cosh (l+v)*cosh (l-v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cosh_product l v) (mul_nonneg hp hq)
  have ha : 2*(M*exp e) ≤ P+Q := by
    have hn : 0 ≤ M*exp e := mul_nonneg hm (exp_pos _).le
    nlinarith [sq_nonneg (P-Q)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp e) hm
  unfold e at hh ha
  linarith

theorem binaryDensity_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t m x : ℝ) :
    2*binaryDensity a b t m * (1-(1+t^2/4)*x^2/2) ≤
      binaryDensity a b t (m+x) + binaryDensity a b t (m-x) := by
  let y := m-t/2
  let l := logRatio a b + t*y/2
  let v := t*x/2
  have hp : binaryDensity a b t (m+x) * cosh (l+v) =
      factor a b t * exp (-(y+x)^2/2) := by
    simpa only [show t/2+(y+x) = m+x by unfold y; ring,
      show logRatio a b + t*(y+x)/2 = l+v by unfold l v; ring] using cancel_cosh ha hb t (y+x)
  have hq : binaryDensity a b t (m-x) * cosh (l-v) =
      factor a b t * exp (-(y-x)^2/2) := by
    simpa only [show t/2+(y-x) = m-x by unfold y; ring,
      show logRatio a b + t*(y-x)/2 = l-v by unfold l v; ring] using cancel_cosh ha hb t (y-x)
  have hm : binaryDensity a b t m * cosh l = factor a b t * exp (-y^2/2) := by
    simpa only [show t/2+y=m by unfold y; ring] using cancel_cosh ha hb t y
  rw [show (1+t^2/4)*x^2 = x^2+v^2 by unfold v; ring]
  apply pair_aux (l := l) (binaryDensity_nonneg ha hb _ _)
    (binaryDensity_nonneg ha hb _ _) (binaryDensity_nonneg ha hb _ _)
  rw [hp,hq,hm,mul_mul_mul_comm,← exp_add,mul_pow,sq (exp _),← exp_add,← sq (factor a b t),mul_assoc ((factor a b t)^2),← exp_add]
  congr 2
  ring

theorem midpoint_cell {f : ℝ → ℝ} (hf : Continuous f) {h K m : ℝ} (hh : 0 ≤ h)
    (hp : ∀ x : ℝ, 2*f m * (1-K*x^2/2) ≤ f (m+x) + f (m-x)) :
    h*f m * (1-K*h^2/24) ≤ ∫ y in m-h/2..m+h/2, f y := by
  have he : (∫ x in (0:ℝ)..h/2, 2*f m*(1-K*x^2/2)) = h*f m*(1-K*h^2/24) := by
    have h1 : IntervalIntegrable (fun x : ℝ => K*x^2/2) volume 0 (h/2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const h1,
      intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
    norm_num
    ring
  have hx : IntervalIntegrable (fun x => f (m+x)) volume 0 (h/2) :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hy : IntervalIntegrable (fun x => f (m-x)) volume 0 (h/2) :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [← he]
  refine le_trans (intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ h/2)
    (by exact (show Continuous (fun x : ℝ => 2*f m*(1-K*x^2/2)) by fun_prop).intervalIntegrable _ _)
      (hx.add hy) (fun x _ => hp x)) ?_
  change (∫ x in (0:ℝ)..h/2, f (m+x) + f (m-x)) ≤ _
  rw [intervalIntegral.integral_add hx hy, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,add_zero,sub_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

theorem binary_midpoint_cell {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h)
    (t m : ℝ) :
    h * binaryDensity a b t m * (1-(1+t^2/4)*h^2/24) ≤
      ∫ y in m-h/2..m+h/2, binaryDensity a b t y :=
  midpoint_cell (binaryDensity_continuous ha hb t) hh (binaryDensity_pair ha hb t m)

def binarySum (a b t y h : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, h * binaryDensity a b t (y+i*h+h/2) * (1-(1+t^2/4)*h^2/24)

theorem binarySum_interval {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h)
    (t y : ℝ) (n : ℕ) :
    binarySum a b t y h n ≤ ∫ z in y..y+n*h, binaryDensity a b t z := by
  have hc := binaryDensity_continuous ha hb t
  unfold binarySum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he := binary_midpoint_cell ha hb hh t (y+n*h+h/2)
    rw [show y+n*h+h/2-h/2 = y+n*h by ring,
      show y+n*h+h/2+h/2 = y+(↑(n+1):ℝ)*h by push_cast; ring] at he
    exact (add_le_add ih he).trans_eq
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _))

theorem binarySum_le {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h)
    (t y : ℝ) (n : ℕ) : binarySum a b t y h n ≤ binaryLoss a b t := by
  apply (binarySum_interval ha hb hh t y n).trans
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity))]
  exact setIntegral_le_integral (binaryDensity_integrable ha hb t)
    (Filter.Eventually.of_forall (binaryDensity_nonneg ha hb t))

/-- The 960 midpoint cells in the binary table, with coordinates
measured from the midpoint between the two states. -/
def binaryTable (a b t : ℝ) := binarySum a b t (t/2-6) (1/80) 960

theorem binaryTable_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    binaryTable a b t ≤ binaryLoss a b t :=
  binarySum_le ha hb (by norm_num) _ _ _

def BinaryBound (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ i < 18, ∀ j ≤ 923, (T.binary (i+1) j:ℝ) / 10^12 ≤
    max 0 (binaryTable (weight r i) (weight r (i+1)) (j/80))

def floorBinary (r : ℝ) (i j : ℕ) :=
  ⌊max 0 (binaryTable (weight r (i-1)) (weight r i) (j/80)) * 10^12⌋₊

theorem floorBinary_bound (r : ℝ) (T : DP.Tables) :
    BinaryBound r {T with binary := floorBinary r} := by
  intro i _ j _
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
  simp only [floorBinary,Nat.add_sub_cancel]
  exact Nat.floor_le (mul_nonneg (le_max_left _ _) (by norm_num))

def binaryInteractions (T : DP.Tables) (s : ℕ → DP.Symbol) :=
  ((∑ i ∈ Finset.range 18,
    if s i = DP.overflow ∨ s (i+1) = DP.overflow then 0
    else T.binary (i+1) (DP.spacing (s i) (s (i+1))).toNat : ℕ) : ℝ) / 10^12

theorem binaryInteractions_int (T : DP.Tables) (s : ℕ → ℝ) :
    Integrable (fun z => binaryInteractions T (code s z)) phase := by
  refine table_integrable (by norm_num : (0:ℝ)<1/80) (displacements s) (binaryInteractions T) ?_
  intro a b hab
  unfold binaryInteractions
  apply congrArg (fun n : ℕ => (n:ℝ)/10^12)
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hab i (by omega),hab (i+1) (by omega)]

theorem binaryInteractions_le {r : ℝ} {T : DP.Tables} (h : BinaryBound r T)
    {s : ℕ → ℝ} (hs : Monotone s) (z : ℝ) :
    binaryInteractions T (code s z) ≤ roundedBinary r s z := by
  unfold binaryInteractions roundedBinary
  rw [Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hw (j) : 0 < weight r j := exp_pos _
  split
  · rw [Nat.cast_zero,zero_div]
    exact binaryLoss_nonneg (hw _).le (hw _).le _
  next hne =>
    let n := DP.spacing (code s z i) (code s z (i+1))
    have hn : 0 ≤ n := code_feasible hs z i hi'
    have he : n = 203 + ((code s z (i+1)).val:ℤ) - (code s z i).val := by
      unfold n DP.spacing
      rw [ite_eq_right hne]
    have hmax : n.toNat ≤ 923 := by
      have hx := (code s z (i+1)).isLt
      have hy : (code s z (i+1)).val ≠ 721 := fun h' => (not_or.mp hne).2 (Fin.ext h')
      omega
    refine le_trans (h i hi' n.toNat hmax) ?_
    have eq : (n.toNat:ℝ)/80 = roundedGap (1/80) 203 (displacements s i)
        (displacements s (i+1)) z := by
      rw [regular_gap _ _ _ _ (not_or.mp hne).1 (not_or.mp hne).2]
      have hcast : (n.toNat:ℝ) = 203 + ((code s z (i+1)).val:ℝ) - (code s z i).val := by
        exact_mod_cast (Int.toNat_of_nonneg hn).trans he
      rw [hcast]
      unfold code
      ring
    rw [eq]
    exact max_le (binaryLoss_nonneg (hw _).le (hw _).le _) (binaryTable_le (hw _) (hw _) _)

theorem binaryInteractions_bound {r : ℝ} {T : DP.Tables} (h : BinaryBound r T)
    {s : ℕ → ℝ} (hs : Monotone s) :
    (∫ z, binaryInteractions T (code s z) ∂phase) ≤
      (∑ i ∈ Finset.range 19, weight r i * ((1/80)^2/8)) +
      ∑ i ∈ Finset.range 18, binaryLoss (weight r i) (weight r (i+1)) (gap s i) :=
  (integral_mono (binaryInteractions_int T s) (roundedBinary_int r s)
    (binaryInteractions_le h hs)).trans (roundedBinary_bound r s)

end
end Witsenhausen.ChainCertificate
