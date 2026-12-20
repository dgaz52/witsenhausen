module
public import Witsenhausen.SharedRisk
public import Witsenhausen.TailEnvelope
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Witsenhausen.ReceiverIntegral
open MeasureTheory SharedRisk TailEnvelope

/-- The observation measure is restricted to the positive side. The tail density
includes the source density and is cut off on the positive source interval. -/
def tail (p : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (y : ℝ) : ℝ → ℝ :=
  (Set.Ioc z a).indicator (fun x => p x * k y x)

def loss (p s : ℝ → ℝ) (c k : ℝ → ℝ → ℝ) (x y : ℝ) :=
  share volume (c y) (tail p k y) * (k y x * (s x - mean volume s (c y))^2)

variable (ν : Measure ℝ) [SFinite ν] (p s : ℝ → ℝ) (c k : ℝ → ℝ → ℝ)

def penalty (x : ℝ) := ∫ y, loss p s c k x y ∂ν

theorem exchange
    (h : Integrable (Function.uncurry (fun x y => loss p s c k x y * p x))
      ((volume.restrict (Set.uIoc z a)).prod ν)) :
    (∫ x in z..a, penalty ν p s c k x * p x) =
      ∫ y, share volume (c y) (tail p k y) *
        risk volume s (tail p k y) (mean volume s (c y)) ∂ν := by
  unfold penalty
  simp_rw [← integral_mul_const]
  rw [intervalIntegral_integral_swap h]
  apply integral_congr_ae
  filter_upwards with y
  rw [intervalIntegral.integral_of_le (cut_range.1.trans cut_range.2)]
  unfold risk
  rw [← integral_const_mul]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioc z a
  · simp only [Set.indicator_of_mem hx, loss, tail]
    ring
  · simp [hx, tail]

/-- Refitting on the core leaves a per-source penalty on both symmetric tails. -/
theorem split_cost (r : ℝ → ℝ) (J movement : ℝ)
    (d : ∀ᵐ y ∂ν, Slice volume s (c y) (tail p k y))
    (i₁ : Integrable (fun y => risk volume s (c y) (mean volume s (c y))) ν)
    (i₂ : Integrable (fun y => share volume (c y) (tail p k y) *
      risk volume s (tail p k y) (mean volume s (c y))) ν)
    (i₃ : Integrable (fun y => risk volume s (c y) (r y)) ν)
    (i₄ : Integrable (fun y => risk volume s (tail p k y) (r y)) ν)
    (h : Integrable (Function.uncurry (fun x y => loss p s c k x y * p x))
      ((volume.restrict (Set.uIoc z a)).prod ν))
    (im : IntervalIntegrable (fun x => (x - s x)^2 / 25 * p x) volume z a)
    (ip : IntervalIntegrable (fun x => penalty ν p s c k x * p x) volume z a)
    (full : movement + 2 * ((∫ x in z..a, (x - s x)^2 / 25 * p x) +
      (∫ y, risk volume s (c y) (r y) ∂ν) +
      (∫ y, risk volume s (tail p k y) (r y) ∂ν)) ≤ J) :
    (movement + 2 * (∫ y, risk volume s (c y) (mean volume s (c y)) ∂ν)) +
      2 * (∫ x in z..a, ((x - s x)^2 / 25 + penalty ν p s c k x) * p x) ≤ J := by
  have bound := shared_receiver c (tail p k) r d i₁ i₂ i₃ i₄
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add im ip, exchange ν p s c k h]
  linarith only [bound, full]

end Witsenhausen.ReceiverIntegral
