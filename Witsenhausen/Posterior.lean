module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Witsenhausen.Posterior
open Finset
variable {ι : Type*} [Fintype ι]

def weight (p t : ι → ℝ) (u : ℝ) (i : ι) : ℝ :=
  p i * Real.exp (-(t i)^2 / 2 + u * t i)

omit [Fintype ι] in
theorem weight_nonneg {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (u : ℝ) (i : ι) :
    0 ≤ weight p t u i := mul_nonneg (hp i) (Real.exp_pos _).le

/-- Compare the likelihood ratio with its value at the cut. -/
theorem transport {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (P : ι → Prop) [DecidablePred P] {u w c : ℝ}
    (low : ∀ i, P i → (w-u)*t i ≤ (w-u)*c)
    (high : ∀ i, ¬P i → (w-u)*c ≤ (w-u)*t i)
    (h : 50 * (∑ i, if P i then weight p t u i else 0) ≤ ∑ i, weight p t u i) :
    50 * (∑ i, if P i then weight p t w i else 0) ≤ ∑ i, weight p t w i := by
  let k := Real.exp ((w-u)*c)
  have ratio (i : ι) : weight p t w i = Real.exp ((w-u)*t i) * weight p t u i := by
    unfold weight
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  apply sub_nonpos.mp
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k from
    (Real.exp_pos _).le) (sub_nonpos.mpr h))
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : P i
  · simp only [ite_eq_left hi]
    have bound : weight p t w i ≤ k * weight p t u i := by
      rw [ratio]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (low i hi))
        (weight_nonneg hp u i)
    linarith only [bound]
  · simp only [ite_eq_right hi]
    have bound : k * weight p t u i ≤ weight p t w i := by
      rw [ratio]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (high i hi))
        (weight_nonneg hp u i)
    linarith only [bound]

theorem phase_bound {l r x v : ℝ} (hw : r-l ≤ 12) (hl : l ≤ x) (hr : x ≤ r)
    (hv : |v| ≤ 1/5) :
    7/25 ≤ Real.cos (v*(x-(l+r)/2)) := by
  let y := v*(x-(l+r)/2)
  have bound : |y| ≤ 6/5 := by
    have dist : |x-(l+r)/2| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold y
    rw [abs_mul]
    exact (mul_le_mul hv dist (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hs : Real.sin (y/2)^2 ≤ (y/2)^2 := Real.sin_sq_le_sq
  have hy : y^2 ≤ (6/5 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) bound 2
  change 7/25 ≤ Real.cos y
  rw [show y = 2*(y/2) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [hy, hs]

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

def mix (q t : ι → ℝ) (v : ℝ) : ℂ :=
  ∑ i, (q i : ℂ) * phase (v*t i)

theorem rotated (q t : ι → ℝ) (v c : ℝ) :
    (phase (-(v*c)) * mix q t v).re = ∑ i, q i * Real.cos (v*(t i-c)) := by
  unfold mix
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : phase (-(v*c)) * phase (v*t i) = phase (v*(t i-c)) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_left_comm, eq]
  simp only [phase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

theorem strip_lower {q t : ι → ℝ} {l r v : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hw : r-l ≤ 12) (hv : |v| ≤ 1/5)
    (hl : 50 * (∑ i, if t i < l then q i else 0) ≤ ∑ i, q i)
    (hr : 50 * (∑ i, if r < t i then q i else 0) ≤ ∑ i, q i) :
    (∑ i, q i) / 6 ≤ ‖mix q t v‖ := by
  let c := (l+r)/2
  have point (i : ι) :
      7/25*q i - 32/25*(if t i < l then q i else 0) -
        32/25*(if r < t i then q i else 0) ≤ q i * Real.cos (v*(t i-c)) := by
    have base := mul_le_mul_of_nonneg_left
      (show (-1 : ℝ) ≤ Real.cos (v*(t i-c)) from Real.neg_one_le_cos _) (hq i)
    by_cases left : t i < l
    · by_cases right : r < t i
      · rw [ite_eq_left left, ite_eq_left right]
        linarith only [base, hq i]
      · rw [ite_eq_left left, ite_eq_right right]
        linarith only [base]
    · by_cases right : r < t i
      · rw [ite_eq_right left, ite_eq_left right]
        linarith only [base]
      · rw [ite_eq_right left, ite_eq_right right]
        have core : 7/25 ≤ Real.cos (v*(t i-c)) :=
          phase_bound hw (le_of_not_gt left) (le_of_not_gt right) hv
        linarith only [mul_le_mul_of_nonneg_left core (hq i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have total : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq i)
  have hr' := Complex.abs_re_le_norm (phase (-(v*c)) * mix q t v)
  rw [rotated, norm_mul, phase_norm, one_mul] at hr'
  exact le_trans (by linarith only [hsum, hl, hr, total]) ((le_abs_self _).trans hr')

/-- For a continuous observation cell only its two endpoint tests are needed. -/
theorem cell_lower {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {a b u l r v : ℝ} (ha : a ≤ u) (hb : u ≤ b)
    (hw : r-l ≤ 12) (hv : |v| ≤ 1/5)
    (hl : 50 * (∑ i, if t i < l then weight p t a i else 0) ≤ ∑ i, weight p t a i)
    (hr : 50 * (∑ i, if r < t i then weight p t b i else 0) ≤ ∑ i, weight p t b i) :
    (∑ i, weight p t u i) / 6 ≤ ‖mix (weight p t u) t v‖ := by
  apply strip_lower (weight_nonneg hp u) hw hv
  · exact transport hp (fun i => t i < l) (c := l) (u := a)
      (fun _ hi => mul_le_mul_of_nonneg_left (le_of_lt hi) (sub_nonneg.mpr ha))
      (fun _ hi => mul_le_mul_of_nonneg_left (le_of_not_gt hi) (sub_nonneg.mpr ha)) hl
  · exact transport hp (fun i => r < t i) (c := r) (u := b)
      (fun _ hi => mul_le_mul_of_nonpos_left (le_of_lt hi) (sub_nonpos.mpr hb))
      (fun _ hi => mul_le_mul_of_nonpos_left (le_of_not_gt hi) (sub_nonpos.mpr hb)) hr

/-- Bound on the density-normalized square of the first moment. -/
theorem gain {q t : ι → ℝ} {v : ℝ} (hq : ∀ i, 0 ≤ q i)
    (ht : ∀ i, |t i| ≤ 77) (positive : 0 < ∑ i, q i)
    (lower : (∑ i, q i)/6 ≤ ‖mix q t v‖) :
    mix q t v ≠ 0 ∧
    ‖(mix (fun i => q i*t i) t v)^2 / mix q t v‖ ≤ 6*77^2*(∑ i, q i) := by
  have pos := lt_of_lt_of_le (div_pos positive (by norm_num : (0:ℝ) < 6)) lower
  refine ⟨norm_pos_iff.mp pos, ?_⟩
  have num : ‖mix (fun i => q i*t i) t v‖ ≤ 77*(∑ i, q i) := by
    unfold mix
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hq i), mul_comm (77 : ℝ)]
    exact mul_le_mul_of_nonneg_left (ht i) (hq i)
  rw [norm_div, norm_pow, div_le_iff₀ pos]
  refine (pow_le_pow_left₀ (norm_nonneg _) num 2).trans ?_
  calc
    _ = 6*77^2*(∑ i, q i)*((∑ i, q i)/6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)


/-- A finite list of quantile tests, including the endpoint at the
start of the unbounded right tail. -/
structure Tests (p t : ι → ℝ) (n : ℕ) where
  left : ℕ → ℝ
  right : ℕ → ℝ
  low : ∀ j ≤ n,
    50 * (∑ i, if t i < left j then weight p t j i else 0) ≤ ∑ i, weight p t j i
  high : ∀ j ≤ n,
    50 * (∑ i, if right j < t i then weight p t j i else 0) ≤ ∑ i, weight p t j i
  width : ∀ j < n, right (j+1) - left j ≤ 12
  last : ∀ i, t i ≤ left n + 12

theorem right_strip {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {n : ℕ}
    (cert : Tests p t n) {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ 1/5) :
    (∑ i, weight p t u i) / 6 ≤ ‖mix (weight p t u) t v‖ := by
  by_cases he : (n : ℝ) ≤ u
  · refine cell_lower hp he (le_refl u) (r := cert.left n + 12)
      (l := cert.left n) (by linarith) hv (cert.low n le_rfl) ?_
    have h (i : ι) : ¬cert.left n + 12 < t i := not_lt_of_ge (cert.last i)
    simp only [h, ite_false, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonneg fun i _ => weight_nonneg hp u i
  · let j := ⌊u⌋₊
    have ha : (j : ℝ) ≤ u := Nat.floor_le hu
    have hb : u ≤ ((j+1 : ℕ) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one u).le
    have hj : j < n := by
      exact_mod_cast ha.trans_lt (lt_of_not_ge he)
    exact cell_lower hp ha hb (cert.width j hj) hv (cert.low j hj.le)
      (cert.high (j+1) hj)

theorem right_gain {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (live : ∃ i, 0 < p i) (ht : ∀ i, |t i| ≤ 77) {n : ℕ}
    (cert : Tests p t n) {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ 1/5) :
    mix (weight p t u) t v ≠ 0 ∧
    ‖(mix (fun i => weight p t u i * t i) t v)^2 / mix (weight p t u) t v‖ ≤
      6*77^2*(∑ i, weight p t u i) := by
  obtain ⟨j, hj⟩ := live
  have positive : 0 < ∑ i, weight p t u i := Finset.sum_pos'
    (fun i _ => weight_nonneg hp u i) ⟨j, Finset.mem_univ _, mul_pos hj (Real.exp_pos _)⟩
  exact gain (weight_nonneg hp u) ht positive (right_strip hp cert hu hv)


/-- The same test on the reflected atoms handles the other half-line. -/
theorem strip_gain {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (live : ∃ i, 0 < p i) (ht : ∀ i, |t i| ≤ 77) {n : ℕ}
    (cert : Tests p t n) (mirror : Tests p (fun i => -t i) n)
    (u : ℝ) {v : ℝ} (hv : |v| ≤ 1/5) :
    mix (weight p t u) t v ≠ 0 ∧
    ‖(mix (fun i => weight p t u i * t i) t v)^2 / mix (weight p t u) t v‖ ≤
      6*77^2*(∑ i, weight p t u i) := by
  rcases le_total 0 u with hu | hu
  · exact right_gain hp live ht cert hu hv
  have H := right_gain hp live (t := fun i => -t i)
    (fun i => by simpa using ht i) mirror (neg_nonneg.mpr hu)
    (v := -v) (by simpa using hv)
  have he : weight p (fun i => -t i) (-u) = weight p t u := by
    funext i
    simp only [weight, neg_sq, neg_mul_neg]
  rw [he] at H
  have hd (q : ι → ℝ) : mix q (fun i => -t i) (-v) = mix q t v := by
    simp only [mix, neg_mul_neg]
  rw [hd, hd] at H
  have hn : mix (fun i => weight p t u i * -t i) t v =
      -mix (fun i => weight p t u i * t i) t v := by
    simp only [mix, mul_neg, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hn, neg_sq] at H
  exact H

end Witsenhausen.Posterior
