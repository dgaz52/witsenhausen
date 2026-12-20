module

public import Witsenhausen.NumericalSolver

@[expose] public section


namespace Witsenhausen.Numeric

theorem decoder_spec {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (y : ℚ) (q : ℕ) :
    ((decoder B H r y q).1 : ℝ) ≤ g_c B H (repCode m l r) y ∧
    g_c B H (repCode m l r) y ≤ ((decoder B H r y q).2 : ℝ) := by
  unfold decoder
  dsimp only
  split
  · rename_i pos
    have e := expNegBounds_spec ((H:ℚ)*(1+|y|)) (by positivity) q
    have h := quotientBounds_spec (2*|y|+B) (poly r y) (derivPoly r y) pos e.1 e.2
    simpa [g_c, clippedDecoder, denomFloor, linearEnvelope, neg_mul] using h
  · simpa [g_c] using abs_le.mp (abs_clippedDecoder_le (Nat.cast_nonneg B) H
      (A_c (repCode m l r)) (A_c_deriv (repCode m l r)) y)

theorem noiseLoss_spec {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (t v : ℚ) (q : ℕ) :
    let x := ((t:ℝ) - g_c B H (repCode m l r) ((t:ℝ)+v))^2
    ((noiseLoss B H r t v q).1 : ℝ) ≤ x ∧ x ≤ ((noiseLoss B H r t v q).2 : ℝ) := by
  have e := decoder_spec B H r (t+v) q
  simpa only [noiseLoss, Rat.cast_add] using squareBounds_spec t e.1 e.2

theorem narrow_lt {d : ℕ} {a : ℚ × ℚ} (h : narrow d a = true) :
    (a.2 : ℝ) - a.1 < 1/2^d := by
  have e := (of_decide_eq_true h).2
  simpa using (Rat.cast_lt (K := ℝ)).mpr e

def Accurate (x : ℝ) (a : ℚ) (d : ℕ) : Prop :=
  0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ x ∧ x - a < 2 / 2^d

theorem checked_entries (z : Params) (k σ : ℚ) (hk : 0 < k) (q : ℕ)
    (hc : z.checkWidths q = true) (i : Fin z.cells) :
    let d := z.data k σ q
    Accurate (stdGauss.real (Set.Ioc ((mid z.R i - z.R / (z.cells:ℚ) : ℚ):ℝ)
      ((mid z.R i + z.R / (z.cells:ℚ) : ℚ):ℝ))) (d.w i) z.d ∧
    ∀ j : Fin z.actions,
      Accurate ((k:ℝ) * ((mid z.T j:ℝ) - σ * (mid z.R i:ℝ))^2) (d.a i j) z.d ∧
      ∀ r : RectIdx z.m z.l,
        Accurate (((mid z.T j:ℝ) - g_c z.B z.H (repCode z.m z.l r)
          ((mid z.T j:ℝ) + (mid z.R i:ℝ)))^2) (d.h r j i) z.d := by
  unfold Params.checkWidths at hc
  obtain ⟨hw, hh⟩ := of_decide_eq_true hc i
  have e := massBounds_spec (mid z.R i - z.R / (z.cells:ℚ))
    (mid z.R i + z.R / (z.cells:ℚ)) (by
      have : (0:ℚ) ≤ z.R / (z.cells:ℚ) := by positivity
      linarith) q
  refine ⟨DyadicRounding.lower_spec (by positivity) e.1 e.2 (narrow_lt hw), ?_⟩
  intro j
  constructor
  · let a := k * (mid z.T j - σ * mid z.R i)^2
    have ha : 0 ≤ a := by unfold a; positivity
    have h := DyadicRounding.lower_spec (d := z.d) (a := a) (b := a)
      (Rat.cast_nonneg.mpr ha) le_rfl le_rfl (by rw [sub_self]; positivity)
    simpa only [Accurate, Params.data, a, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub] using h
  · intro r
    have h := noiseLoss_spec z.B z.H r (mid z.T j) (mid z.R i) q
    exact DyadicRounding.lower_spec (sq_nonneg _) h.1 h.2 (narrow_lt (hh j r))
end Witsenhausen.Numeric

