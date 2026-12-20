module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic loss for a receiver shared by two source regions. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Witsenhausen.SharedRisk

variable {X : Type*} [MeasurableSpace X]

def risk (μ : Measure X) (s w : X → ℝ) (r : ℝ) : ℝ :=
  ∫ x, w x * (s x - r)^2 ∂μ

/-- Unnormalized core and tail likelihoods at one observation. -/
structure Slice (μ : Measure X) (s c h : X → ℝ) : Prop where
  core_pos : 0 < ∫ x, c x ∂μ
  tail_pos : 0 < ∫ x, h x ∂μ
  tail_nonneg : ∀ x, 0 ≤ h x
  core_int : Integrable c μ
  tail_int : Integrable h μ
  first_int : Integrable (fun x => c x * s x) μ
  core_sq : ∀ r : ℝ, Integrable (fun x => c x * (s x - r)^2) μ
  tail_sq : ∀ r : ℝ, Integrable (fun x => h x * (s x - r)^2) μ

def mean (μ : Measure X) (s c : X → ℝ) : ℝ :=
  (∫ x, c x * s x ∂μ) / (∫ x, c x ∂μ)

def share (μ : Measure X) (c h : X → ℝ) : ℝ :=
  (∫ x, c x ∂μ) / ((∫ x, c x ∂μ) + (∫ x, h x ∂μ))

variable {μ : Measure X} {s c h : X → ℝ}

theorem core_identity (d : Slice μ s c h) (r : ℝ) :
    risk μ s c r = risk μ s c (mean μ s c) +
      (∫ x, c x ∂μ) * (r - mean μ s c)^2 := by
  let g := mean μ s c
  have centered : (∫ x, c x * (s x - g) ∂μ) = 0 := by
    simp only [mul_sub]
    rw [integral_sub d.first_int (d.core_int.mul_const g), integral_mul_const]
    apply sub_eq_zero.mpr
    rw [mul_comm (∫ x, c x ∂μ)]
    exact (div_mul_cancel₀ _ d.core_pos.ne').symm
  have ic : Integrable (fun x => c x * (s x - g)) μ := by
    simp only [mul_sub]
    exact d.first_int.sub (d.core_int.mul_const g)
  have isq : Integrable (fun x => c x * (s x - g)^2 + c x * (r - g)^2) μ :=
    (d.core_sq g).add (d.core_int.mul_const ((r - g)^2))
  calc
    risk μ s c r =
        ∫ x, (c x * (s x - g)^2 + c x * (r - g)^2) -
          c x * (s x - g) * (2 * (r - g)) ∂μ := by
      unfold risk
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by ring)
    _ = _ := by
      rw [integral_sub isq (ic.mul_const _),
        integral_add (d.core_sq g) (d.core_int.mul_const _),
        integral_mul_const, integral_mul_const, centered, zero_mul, sub_zero]
      rfl

theorem square_bound (P H t g r w : ℝ) (hw : 0 ≤ w) :
    H * P * (w * (t - g)^2) ≤
      H * (P + H) * (w * (t - r)^2) +
        w * (P * (P + H) * (r - g)^2) := by
  linarith only [mul_nonneg hw (sq_nonneg (H * (t - r) - P * (r - g)))]

theorem tail_charge (d : Slice μ s c h) (g r : ℝ) :
    share μ c h * risk μ s h g ≤
      (∫ x, c x ∂μ) * (r - g)^2 + risk μ s h r := by
  let P := ∫ x, c x ∂μ
  let H := ∫ x, h x ∂μ
  have hp : 0 < P := d.core_pos
  have hh : 0 < H := d.tail_pos
  have hm :
      (∫ x, H * P * (h x * (s x - g)^2) ∂μ) ≤
      ∫ x, H * (P + H) * (h x * (s x - r)^2) +
        h x * (P * (P + H) * (r - g)^2) ∂μ := by
    apply integral_mono ((d.tail_sq g).const_mul (H * P))
      (((d.tail_sq r).const_mul (H * (P + H))).add
        (d.tail_int.mul_const (P * (P + H) * (r - g)^2)))
    intro x
    exact square_bound P H (s x) g r (h x) (d.tail_nonneg x)
  rw [integral_add ((d.tail_sq r).const_mul _) (d.tail_int.mul_const _),
    integral_const_mul, integral_const_mul, integral_mul_const] at hm
  change H * P * risk μ s h g ≤
    H * (P + H) * risk μ s h r + H * (P * (P + H) * (r - g)^2) at hm
  change P / (P + H) * risk μ s h g ≤ P * (r - g)^2 + risk μ s h r
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (add_pos hp hh)).mpr
  apply le_of_mul_le_mul_left _ hh
  linarith only [hm]

theorem slice_bound (d : Slice μ s c h) (r : ℝ) :
    risk μ s c (mean μ s c) + share μ c h * risk μ s h (mean μ s c) ≤
      risk μ s c r + risk μ s h r := by
  rw [core_identity d r, add_assoc]
  exact add_le_add le_rfl (tail_charge d _ _)


/-- Across observations, allow the selected tail to depend on the observation.
This permits selecting the positive and negative tails on opposite half-lines. -/
theorem shared_receiver {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (C T : Y → X → ℝ) (r : Y → ℝ) (d : ∀ᵐ y ∂ν, Slice μ s (C y) (T y))
    (i₁ : Integrable (fun y => risk μ s (C y) (mean μ s (C y))) ν)
    (i₂ : Integrable (fun y => share μ (C y) (T y) * risk μ s (T y) (mean μ s (C y))) ν)
    (i₃ : Integrable (fun y => risk μ s (C y) (r y)) ν)
    (i₄ : Integrable (fun y => risk μ s (T y) (r y)) ν) :
    (∫ y, risk μ s (C y) (mean μ s (C y)) ∂ν) +
      (∫ y, share μ (C y) (T y) * risk μ s (T y) (mean μ s (C y)) ∂ν) ≤
      (∫ y, risk μ s (C y) (r y) ∂ν) + (∫ y, risk μ s (T y) (r y) ∂ν) := by
  rw [← integral_add i₁ i₂, ← integral_add i₃ i₄]
  apply integral_mono_ae (i₁.add i₂) (i₃.add i₄)
  filter_upwards [d] with y hy
  exact slice_bound hy (r y)

/-- Propagate bounds on the core and tail observation densities. -/
theorem share_lower (d : Slice μ s c h) {p q : ℝ}
    (hp : 0 < p) (hc : p ≤ ∫ x, c x ∂μ) (ht : (∫ x, h x ∂μ) ≤ q) :
    p / (p + q) ≤ share μ c h := by
  have hq := lt_of_lt_of_le d.tail_pos ht
  unfold share
  apply (div_le_div_iff₀ (add_pos hp hq) (add_pos d.core_pos d.tail_pos)).mpr
  linarith only [mul_le_mul hc ht d.tail_pos.le d.core_pos.le]

/-- A lower bound on the tail risk if the core mean stays below a threshold. -/
theorem tail_risk_lower (d : Slice μ s c h) {m : ℝ}
    (hg : mean μ s c ≤ m)
    (hi : Integrable (fun x => h x * (max (s x - m) 0)^2) μ) :
    (∫ x, h x * (max (s x - m) 0)^2 ∂μ) ≤ risk μ s h (mean μ s c) := by
  apply integral_mono hi (d.tail_sq _)
  intro x
  apply mul_le_mul_of_nonneg_left _ (d.tail_nonneg x)
  rcases le_total (s x - m) 0 with h' | h'
  · rw [max_eq_right h', zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left h']
    exact pow_le_pow_left₀ h' (sub_le_sub_left hg _) 2

end Witsenhausen.SharedRisk
