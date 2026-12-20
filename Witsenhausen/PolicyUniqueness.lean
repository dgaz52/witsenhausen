module

public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section


open MeasureTheory

namespace Witsenhausen

/-- For a fixed first state, strict convexity forces any two optimal decoders to
agree under the observation law. This argument requires no continuity of either decoder. -/
theorem optimal_decoder_ae_eq {k σ : ℝ} (hk : 0 < k) {f g h : ℝ → ℝ}
    (hg : Admissible σ f g) (hh : Admissible σ f h)
    (hgc : witsCost k σ f g = JStar k σ) (hhc : witsCost k σ f h = JStar k σ) :
    ∀ᵐ p ∂stdGaussProd, g (f (σ * p.1) + p.2) = h (f (σ * p.1) + p.2) := by
  let m : ℝ → ℝ := fun y => (g y + h y) / 2
  have hm : Measurable m := (hg.2.1.add hh.2.1).div_const 2
  let L := fun (d : ℝ → ℝ) (p : ℝ × ℝ) => (f (σ * p.1) - d (f (σ * p.1) + p.2)) ^ 2
  have hgi : Integrable (L g) stdGaussProd := hg.2.2.2
  have hhi : Integrable (L h) stdGaussProd := hh.2.2.2
  have hgap (p : ℝ × ℝ) : L g p + L h p - 2 * L m p =
      (g (f (σ * p.1) + p.2) - h (f (σ * p.1) + p.2)) ^ 2 / 2 := by
    dsimp only [L, m]
    ring
  have hmi : Integrable (L m) stdGaussProd := by
    refine (hgi.add hhi).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hf := hg.1
      unfold L
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L m p from sq_nonneg _)]
      change L m p ≤ L g p + L h p
      linarith [hgap p, sq_nonneg (g (f (σ * p.1) + p.2) - h (f (σ * p.1) + p.2)),
        show 0 ≤ L m p from sq_nonneg _]
  have hma : Admissible σ f m := ⟨hg.1, hm, hg.2.2.1, hmi⟩
  have hmc := JStar_le_witsCost hk.le hma
  rw [witsCost_eq_charges hg] at hgc
  rw [witsCost_eq_charges hh] at hhc
  rw [witsCost_eq_charges hma] at hmc
  have hi : Integrable (fun p => L g p + L h p - 2 * L m p) stdGaussProd :=
    (hgi.add hhi).sub (hmi.const_mul 2)
  have hn : 0 ≤ (fun p => L g p + L h p - 2 * L m p) := by
    intro p
    change 0 ≤ L g p + L h p - 2 * L m p
    rw [hgap]
    positivity
  have hz : ∫ p, L g p + L h p - 2 * L m p ∂stdGaussProd = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    have hadd : Integrable (fun p => L g p + L h p) stdGaussProd := hgi.add hhi
    rw [integral_sub hadd (hmi.const_mul 2), integral_add hgi hhi, integral_const_mul]
    change secondCharge σ f g + secondCharge σ f h - 2 * secondCharge σ f m ≤ 0
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with p hp
  change L g p + L h p - 2 * L m p = 0 at hp
  rw [hgap] at hp
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

end Witsenhausen
