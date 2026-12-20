module
public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section
open MeasureTheory Real

/-!
# Shifted lattice controls for the Gaussian benchmark

Both stages use a common spacing-eight lattice with a deterministic shift.
Averaging the two half-period shifts recursively bounds the cheapest shift.
The Gaussian moment generating function bounds the decoding error.
This is an independent benchmark estimate, weaker than the interval in Chapter 10.
-/

namespace Witsenhausen.Lattice

/-- Squared error of midpoint quantization at unit spacing. -/
noncomputable def err (x : ℝ) := (Int.fract x - 1/2)^2

lemma err_le (x : ℝ) : err x ≤ 1/4 := by
  unfold err
  nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]

lemma split_error (x : ℝ) : err x + err (x+1/2) = err (2*x)/2 + 1/8 := by
  let n := ⌊x⌋
  have h1 : (n:ℝ) ≤ x := Int.floor_le _
  have h2 : x < (n:ℝ)+1 := Int.lt_floor_add_one _
  unfold err Int.fract
  change (x - (n:ℝ) - 1/2)^2 + _ = _
  by_cases h : x < (n:ℝ) + 1/2
  · have a : ⌊x+1/2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have b : ⌊2*x⌋ = 2*n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [a,b]; push_cast; ring
  · have a : ⌊x+1/2⌋ = n+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have b : ⌊2*x⌋ = 2*n+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [a,b]; push_cast; ring

@[fun_prop] lemma measurableFloor : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable

@[fun_prop] lemma floorCast : Measurable (fun x : ℝ => (⌊x⌋:ℝ)) :=
  (show Monotone (fun x : ℝ => (⌊x⌋:ℝ)) from fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)).measurable

lemma int_err (a t : ℝ) : Integrable (fun u => err (a*u+t)) stdGauss := by
  refine (integrable_const (μ := stdGauss) (1/4:ℝ)).mono' ?_ ?_
  · unfold err Int.fract
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with u
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ err (a*u+t) by unfold err; positivity)]
    exact err_le _

noncomputable def M (a t : ℝ) := ∫ u, err (a*u+t) ∂stdGauss

lemma split_M (a t : ℝ) :
    M a (t/2) + M a (t/2 + 1/2) = M (2*a) t /2 + 1/8 := by
  unfold M
  rw [← integral_add (int_err _ _) (int_err _ _)]
  simp_rw [← add_assoc, split_error, show ∀ u, 2*(a*u+t/2) = 2*a*u+t by intro u; ring]
  rw [integral_add ((int_err _ _).div_const _) (integrable_const _), integral_div]
  simp

noncomputable def quant (t x : ℝ) : ℝ := 8 * (⌊x/8+t⌋ + 1/2 - t : ℝ)

lemma mq (t : ℝ) : Measurable (quant t) := by
  unfold quant
  fun_prop

noncomputable def noise (v : ℝ) : ℝ := (⌊v/8+1/2⌋ : ℝ)^2

lemma second (t x v : ℝ) :
    (quant t x - quant t (quant t x + v))^2 = 64 * noise v := by
  unfold quant noise
  rw [show (8 * (⌊x/8+t⌋ + 1/2 - t : ℝ) + v)/8+t =
    v/8+1/2+(⌊x/8+t⌋:ℝ) by ring, Int.floor_add_intCast]
  push_cast
  ring

lemma noise_le (v : ℝ) : noise v ≤ (exp (4*v) + exp (-4*v)) / exp 16 := by
  let n := ⌊v/8+1/2⌋
  have h1 : (n:ℝ) ≤ v/8+1/2 := Int.floor_le _
  have h2 : v/8+1/2 < (n:ℝ)+1 := Int.lt_floor_add_one _
  change (n:ℝ)^2 ≤ _
  rw [add_div, ← exp_sub, ← exp_sub]
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have e : -(n:ℝ) ≤ exp (-2*v-8) := by linarith [Real.add_one_le_exp (-2*v-8)]
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [show -4*v-16 = (-2*v-8)+(-2*v-8) by ring, exp_add, ← sq, ← neg_sq (n:ℝ)]
    exact pow_le_pow_left₀ (by linarith) e _
  · rw [hn]; norm_num; positivity
  · have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have e : (n:ℝ) ≤ exp (2*v-8) := by linarith [Real.add_one_le_exp (2*v-8)]
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [show 4*v-16 = (2*v-8)+(2*v-8) by ring, exp_add, ← sq]
    exact pow_le_pow_left₀ (by linarith) e _


lemma noise_int : Integrable noise stdGauss := by
  refine (((integrable_exp_mul_stdGauss 4).add (integrable_exp_mul_stdGauss (-4))).div_const
    (exp 16)).mono' ?_ ?_
  · unfold noise
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ noise v by unfold noise; positivity)]
    exact noise_le _

lemma noise_avg : (∫ v, noise v ∂stdGauss) ≤ 2 / exp 8 := by
  have h := integral_mono noise_int
    (((integrable_exp_mul_stdGauss 4).add (integrable_exp_mul_stdGauss (-4))).div_const (exp 16))
    noise_le
  change _ ≤ ∫ v, (exp (4*v) + exp (-4*v))/exp 16 ∂stdGauss at h
  rw [integral_div, integral_add (integrable_exp_mul_stdGauss 4)
    (integrable_exp_mul_stdGauss (-4)), stdGauss_mgf, stdGauss_mgf] at h
  norm_num at h
  rw [show (16:ℝ) = 8+8 by norm_num, Real.exp_add] at h
  convert h using 1
  field_simp
  ring

lemma pointwise (k σ t : ℝ) (hk : 0 ≤ k) :
    JStar k σ ≤ k * (64 * M (σ/8) t) + 128 / exp 8 := by
  have h1 : (fun u : ℝ => (quant t (σ*u) - σ*u)^2) =
      fun u => 64 * err (σ/8*u+t) := by
    funext u
    unfold quant err Int.fract
    rw [show σ/8*u+t = σ*u/8+t by ring]
    ring
  have h2 : (fun p : ℝ × ℝ => (quant t (σ*p.1) - quant t (quant t (σ*p.1) + p.2))^2) =
      fun p => 64 * noise p.2 := by
    funext p
    exact second _ _ _
  have ha : Admissible σ (quant t) (quant t) := by
    refine ⟨mq t, mq t, ?_, ?_⟩
    · rw [h1]; exact (int_err _ _).const_mul _
    · rw [h2]; exact (noise_int.comp_snd stdGauss).const_mul _
  apply (JStar_le_witsCost hk ha).trans
  rw [witsCost_eq_charges ha]
  unfold firstCharge secondCharge stdGaussProd M
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_prod _ (noise_int.comp_snd stdGauss)]
  simp only [integral_const, probReal_univ, one_smul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left noise_avg (by norm_num : (0:ℝ) ≤ 64)).trans (by rw [← mul_div_assoc]; norm_num)

lemma refine_phase (a A B C : ℝ) (h : ∀ t, C ≤ A * M a t + B) (t : ℝ) :
    C ≤ (A / 4) * M (2*a) t + (B + A / 16) := by
  linarith only [h (t/2), h (t/2+1/2), congrArg (fun x => A*x) (split_M a t)]

/-- A uniform upper bound independent of the source standard deviation. -/
theorem dyadic_bound (k σ : ℝ) (hk : 0 ≤ k) :
    JStar k σ ≤ k * (171 / 32) + 128 / exp 8 := by
  have h0 : ∀ t, JStar k σ ≤ (64*k) * M (σ/8) t + 128 / exp 8 := by
    intro t
    linarith only [pointwise k σ t hk]
  have h1 := refine_phase _ _ _ _ h0
  have h2 := refine_phase _ _ _ _ h1
  have h3 := refine_phase _ _ _ _ h2
  have h4 := refine_phase _ _ _ _ h3
  have h5 := refine_phase _ _ _ _ h4
  have h6 := h5 0
  have hu (a : ℝ) : M a 0 ≤ 1/4 := by
    simpa [M] using integral_mono (int_err a 0) (integrable_const (μ := stdGauss) (1/4:ℝ))
      (fun u => err_le _)
  linarith only [h6, mul_le_mul_of_nonneg_left (hu (2*(2*(2*(2*(2*(σ/8))))))) hk, hk]

theorem benchmark_bound : controlMinCost (1/25) 5 < 257/1000 := by
  rw [controlMinCost_eq_JStar]
  apply lt_of_le_of_lt (dyadic_bound _ _ (by norm_num))
  have h : (2970:ℝ) < exp 8 := by
    rw [show (8:ℝ) = (8:ℕ)*1 by norm_num, Real.exp_nat_mul]
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
    norm_num
  have e := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 128) (by norm_num : (0:ℝ) < 2970) h.le
  linarith



/-- A square decomposition on the reciprocal-weight family. -/
theorem linear_identity (σ a c : ℝ) (hσ : 0 < σ) :
    witsCost (1/σ^2) σ (fun x => a*x) (fun y => c*y) =
      1 - 1/σ^2 + (a-c)^2 + (σ*a*(1-c)-1/σ)^2 := by
  rw [witsCost_linear]
  field_simp
  ring

/-- For σ ≥ 2 the best linear cost is exactly 1 - 1/σ². -/
theorem linear_optimum {σ : ℝ} (hσ : 2 ≤ σ) :
    IsLeast {v : ℝ | ∃ a c : ℝ,
      witsCost (1/σ^2) σ (fun x => a*x) (fun y => c*y) = v} (1 - 1/σ^2) := by
  have hs : 0 < σ := by linarith
  constructor
  · let a := (1 + √(1-4/σ^2))/2
    refine ⟨a, a, ?_⟩
    have hp : 0 ≤ 1-4/σ^2 := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    have he : σ*a*(1-a)-1/σ = 0 := by
      unfold a
      field_simp
      have h := Real.sq_sqrt hp
      field_simp at h
      nlinarith
    rw [linear_identity _ _ _ hs, he, sub_self]
    ring
  · rintro _ ⟨a,c,rfl⟩
    rw [linear_identity _ _ _ hs]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))

/-- Every linear pair has a cost gap strictly exceeding 0.703 at the benchmark. -/
theorem benchmark_linear_gap (a c : ℝ) :
    controlMinCost (1/25) 5 + 703/1000 <
      witsCost (1/25) 5 (fun x => a*x) (fun y => c*y) := by
  have h := (linear_optimum (show (2:ℝ) ≤ 5 by norm_num)).2
    (show witsCost (1/(5:ℝ)^2) 5 (fun x => a*x) (fun y => c*y) ∈ _ from ⟨a,c,rfl⟩)
  norm_num at h
  linarith [benchmark_bound]

end Witsenhausen.Lattice
