module

public import Witsenhausen.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section


namespace Witsenhausen.Numeric

/-- Degree n truncation for exp(-x). -/
def seriesE {K : Type} [Field K] (x : K) : ℕ → K
  | 0 => 1
  | n+1 => seriesE x n + (-x)^(n+1) / (n+1).factorial

def expNegBounds (x : ℚ) (q : ℕ) : ℚ × ℚ :=
  (max 0 (seriesE x (2*q+1)), seriesE x (2*q))

def seriesA {K : Type} [Field K] (x : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (-1:K)^i * x^(2*i+1) / (↑(2*i+1 : ℕ) : K)

def piBounds (q : ℕ) : ℚ × ℚ :=
  (16 * seriesA (5:ℚ)⁻¹ (2*q+1) - 4 * seriesA (239:ℚ)⁻¹ (2*q),
   16 * seriesA (5:ℚ)⁻¹ (2*q) - 4 * seriesA (239:ℚ)⁻¹ (2*q+1))

def sqrtFloor (x : ℚ) (q : ℕ) : ℚ :=
  Nat.sqrt ⌊x * (2^q : ℚ)^2⌋₊ / (2^q : ℚ)

def normalizer (q : ℕ) : ℚ × ℚ :=
  let z := piBounds q
  (max 1 (sqrtFloor (2*z.1) q), sqrtFloor (2*z.2) q + 1 / (2^q : ℚ))

/-- Antiderivative of the truncated Taylor polynomial for the unnormalized density. -/
def primitiveE {K : Type} [Field K] (x : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (-1/2:K)^i / i.factorial * x^(2*i+1) / (↑(2*i+1 : ℕ) : K)

def massBounds (a b : ℚ) (q : ℕ) : ℚ × ℚ :=
  let d := normalizer q
  let moment := fun n => primitiveE b n - primitiveE a n
  (max 0 (moment (2*q+1) / d.2), min 1 (moment (2*q) / d.1))

private theorem derivE (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => seriesE t (n+1)) (-seriesE x n) x := by
  induction n with
  | zero =>
    simp [seriesE]
    simpa using (hasDerivAt_id' x).neg.const_add 1
  | succ n ih =>
    have h := ih.add ((((hasDerivAt_id' x).neg).pow (n+2)).div_const
      ((n+2).factorial : ℝ))
    convert h using 1
    all_goals try rfl
    simp only [Pi.neg_apply]
    rw [seriesE, Nat.factorial_succ (n+1)]
    push_cast
    field_simp
    ring

private theorem mono_zero {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hn : ∀ x, 0 ≤ x → 0 ≤ g x)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => hn y (interior_subset hy))
  exact hz.ge.trans (hm (Set.mem_Ici.mpr le_rfl) hx hx)

@[simp] private theorem zeroE (n : ℕ) : seriesE (0:ℝ) n = 1 := by
  induction n <;> simp_all [seriesE]

private theorem expNeg_even (q : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ seriesE x (2*q) ∧ seriesE x (2*q+1) ≤ Real.exp (-x) := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_id' y).neg.exp
  induction q generalizing x with
  | zero =>
    have upper (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ seriesE y (2*0) := by
      simpa [seriesE] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    exact ⟨upper x hx, sub_nonneg.mp (mono_zero (by simp)
      (fun y => (hd y).sub (derivE (2*0) y))
      (fun y hy => sub_nonneg.mpr (neg_le_neg (upper y hy))) x hx)⟩
  | succ q ih =>
    rw [Nat.mul_succ]
    have upper (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ seriesE y (2*q+2) :=
      sub_nonneg.mp (mono_zero (by simp)
        (fun z => (derivE (2*q+1) z).sub (hd z))
        (fun z hz => sub_nonneg.mpr (neg_le_neg (ih z hz).2)) y hy)
    exact ⟨upper x hx, sub_nonneg.mp (mono_zero (by simp)
      (fun y => (hd y).sub (derivE (2*q+2) y))
      (fun y hy => sub_nonneg.mpr (neg_le_neg (upper y hy))) x hx)⟩

@[simp] private theorem castE (x : ℚ) (n : ℕ) : ((seriesE x n : ℚ) : ℝ) = seriesE (x:ℝ) n := by
  induction n <;> simp_all [seriesE]

theorem expNegBounds_spec (x : ℚ) (hx : 0 ≤ x) (q : ℕ) :
    ((expNegBounds x q).1 : ℝ) ≤ Real.exp (-(x:ℝ)) ∧
    Real.exp (-(x:ℝ)) ≤ ((expNegBounds x q).2 : ℝ) := by
  obtain ⟨hu,hl⟩ := expNeg_even q x (by exact_mod_cast hx)
  simp only [expNegBounds, Rat.cast_max, Rat.cast_zero, castE]
  exact ⟨max_le (Real.exp_pos _).le hl, hu⟩




private theorem derivSum (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range (n+1),
      c i * t^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ))
      (∑ i ∈ Finset.range (n+1), c i * x^(2*i)) x := by
  apply HasDerivAt.fun_sum (A := fun i (t : ℝ) => c i * t^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ))
  intro i _
  convert (((hasDerivAt_id' x).pow (2*i+1)).const_mul (c i)).div_const (↑(2*i+1 : ℕ) : ℝ) using 1
  simp only [Nat.add_sub_cancel, mul_one]
  field_simp

private theorem derivA (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => seriesA t n)
      ((1 - (-x^2)^(n+1)) / (1 + x^2)) x := by
  convert derivSum (fun i => (-1:ℝ)^i) n x using 1
  all_goals try rfl
  simp only [pow_mul, ← mul_pow, neg_one_mul]
  apply (div_eq_iff (by positivity : (1:ℝ)+x^2 ≠ 0)).mpr
  have h := geom_sum_mul (-x^2) (n+1)
  linarith

private theorem atan_bounds (q : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    seriesA x (2*q+1) ≤ Real.arctan x ∧ Real.arctan x ≤ seriesA x (2*q) := by
  constructor
  · refine sub_nonneg.mp (mono_zero (by simp [seriesA])
      (fun y => (Real.hasDerivAt_arctan y).sub (derivA (2*q+1) y)) ?_ x hx)
    intro y _
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show 2*q+1+1 = 2*(q+1) by omega, pow_mul]
    exact sub_le_self _ (by positivity)
  · refine sub_nonneg.mp (mono_zero (by simp [seriesA])
      (fun y => (derivA (2*q) y).sub (Real.hasDerivAt_arctan y)) ?_ x hx)
    intro y _
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_succ, pow_mul, mul_neg, sub_neg_eq_add]
    exact le_add_of_nonneg_right (by positivity)

theorem piBounds_spec (q : ℕ) :
    ((piBounds q).1 : ℝ) ≤ Real.pi ∧ Real.pi ≤ ((piBounds q).2 : ℝ) := by
  have castA (x : ℚ) (n : ℕ) : ((seriesA x n : ℚ) : ℝ) = seriesA (x:ℝ) n := by
    simp [seriesA]
  simp only [piBounds, Rat.cast_sub, Rat.cast_mul, castA]
  push_cast
  obtain ⟨a, b⟩ := atan_bounds q (5:ℝ)⁻¹ (by positivity)
  obtain ⟨c, d⟩ := atan_bounds q (239:ℝ)⁻¹ (by positivity)
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  constructor <;> linarith

theorem floor_bounds (x : ℚ) (q : ℕ) :
    ((sqrtFloor x q : ℝ))^2 ≤ max 0 (x:ℝ) ∧
    (x:ℝ) ≤ ((sqrtFloor x q : ℝ) + 1/(2:ℝ)^q)^2 := by
  let z := x * (2^q : ℚ)^2
  let n := ⌊z⌋₊
  have lo : (n.sqrt : ℚ)^2 ≤ max 0 z := by
    have h : (n : ℚ) ≤ max 0 z := by
      by_cases hp : 0 ≤ z
      · exact (Nat.floor_le hp).trans (le_max_right _ _)
      · simp [n, Nat.floor_of_nonpos (le_of_not_ge hp)]
    exact le_trans (by exact_mod_cast (show n.sqrt^2 ≤ n by simpa [sq] using Nat.sqrt_le n)) h
  have hi : z ≤ ((n.sqrt : ℚ)+1)^2 := by
    have h : z < (n : ℚ)+1 := Nat.lt_floor_add_one _
    exact h.le.trans (by exact_mod_cast (show n+1 ≤ (n.sqrt+1)^2 by simpa [sq] using Nat.lt_succ_sqrt n))
  have hh : sqrtFloor x q ^ 2 ≤ max 0 x ∧ x ≤ (sqrtFloor x q + 1/(2:ℚ)^q)^2 := by
    change ((n.sqrt:ℚ) / (2:ℚ)^q)^2 ≤ _ ∧ _ ≤ ((n.sqrt:ℚ) / (2:ℚ)^q + _)^2
    rw [div_pow, div_le_iff₀ (by positivity), ← add_div, div_pow, le_div_iff₀ (by positivity)]
    rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]
    exact ⟨lo,hi⟩
  have h₁ := Rat.cast_le (K := ℝ) |>.mpr hh.1
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr hh.2
  simpa only [Rat.cast_pow, Rat.cast_max, Rat.cast_add, Rat.cast_zero, Rat.cast_one,
    Rat.cast_div, Rat.cast_ofNat] using And.intro h₁ h₂

theorem normalizer_spec (q : ℕ) :
    1 ≤ ((normalizer q).1 : ℝ) ∧
    ((normalizer q).1 : ℝ) ≤ Real.sqrt (2*Real.pi) ∧
    Real.sqrt (2*Real.pi) ≤ ((normalizer q).2 : ℝ) := by
  obtain ⟨l,h⟩ := piBounds_spec q
  have a := (floor_bounds (2*(piBounds q).1) q).1
  have b := (floor_bounds (2*(piBounds q).2) q).2
  rw [Rat.cast_mul, Rat.cast_ofNat] at a b
  simp only [normalizer, Rat.cast_max, Rat.cast_one, Rat.cast_add, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨le_max_left _ _, max_le (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])) ?_, ?_⟩
  · exact (Real.le_sqrt (by unfold sqrtFloor; positivity) (by positivity)).mpr
      (a.trans (max_le (by positivity) (by linarith)))
  · exact Real.sqrt_le_iff.mpr ⟨by unfold sqrtFloor; positivity, by linarith⟩

open MeasureTheory ProbabilityTheory

theorem derivPrimitive (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => primitiveE t n) (seriesE (x^2/2) n) x := by
  convert derivSum (fun i => (-1/2:ℝ)^i / i.factorial) n x using 1
  all_goals try rfl
  induction n with
  | zero => simp [seriesE]
  | succ n ih =>
    rw [seriesE, Finset.sum_range_succ, ih]
    rw [show -(x^2/2) = (-1/2) * x^2 by ring, mul_pow, pow_mul]
    ring

private theorem moment_bounds (a b : ℝ) (hab : a ≤ b) (q : ℕ) :
    primitiveE b (2*q+1) - primitiveE a (2*q+1) ≤
      (∫ x in a..b, Real.exp (-(x^2/2))) ∧
    (∫ x in a..b, Real.exp (-(x^2/2))) ≤ primitiveE b (2*q) - primitiveE a (2*q) := by
  have cont (n : ℕ) : Continuous (fun x : ℝ => seriesE (x^2/2) n) := by
    induction n with
    | zero => simp [seriesE, continuous_const]
    | succ n ih => simp only [seriesE]; exact ih.add (by fun_prop)
  have hint (n : ℕ) := (cont n).intervalIntegrable a b (μ := volume)
  have eqn (n : ℕ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => primitiveE x n) (fun x _ => derivPrimitive n x) (hint n)
  have he : IntervalIntegrable (fun x : ℝ => Real.exp (-(x^2/2))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← eqn, ← eqn]
  exact ⟨intervalIntegral.integral_mono_on hab (hint _) he
    (fun x _ => (expNeg_even q _ (by positivity)).2),
    intervalIntegral.integral_mono_on hab he (hint _)
    (fun x _ => (expNeg_even q _ (by positivity)).1)⟩

theorem massBounds_spec (a b : ℚ) (hab : a ≤ b) (q : ℕ) :
    ((massBounds a b q).1 : ℝ) ≤ stdGauss.real (Set.Ioc (a:ℝ) (b:ℝ)) ∧
    stdGauss.real (Set.Ioc (a:ℝ) (b:ℝ)) ≤ ((massBounds a b q).2 : ℝ) := by
  have ab : (a:ℝ) ≤ b := by exact_mod_cast hab
  let m := stdGauss.real (Set.Ioc (a:ℝ) (b:ℝ))
  have m0 : 0 ≤ m := measureReal_nonneg
  have m1 : m ≤ 1 := by
    simp [m]
  have me : m * Real.sqrt (2*Real.pi) =
      ∫ x in (a:ℝ)..(b:ℝ), Real.exp (-(x^2/2)) := by
    unfold m Measure.real stdGauss
    rw [gaussianReal_apply_eq_integral _ (by norm_num : (1:NNReal) ≠ 0),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      intervalIntegral.integral_of_le ab]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div,
      integral_const_mul]
    field_simp
  obtain ⟨lo,hi⟩ := moment_bounds a b ab q
  rw [← me] at lo hi
  obtain ⟨h₀,h₁,h₂⟩ := normalizer_spec q
  have castP (z : ℚ) (n : ℕ) : ((primitiveE z n : ℚ):ℝ) = primitiveE (z:ℝ) n := by
    simp [primitiveE]
  simp only [massBounds, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_one,
    Rat.cast_zero, Rat.cast_sub, castP]
  refine ⟨max_le m0 ?_, le_min m1 ?_⟩
  · exact (div_le_iff₀ (by linarith)).mpr (lo.trans (mul_le_mul_of_nonneg_left h₂ m0))
  · exact (le_div_iff₀ (by linarith)).mpr ((mul_le_mul_of_nonneg_left h₁ m0).trans hi)

end Witsenhausen.Numeric


