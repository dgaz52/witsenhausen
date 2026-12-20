module

public import Witsenhausen.CutoffBounds

@[expose] public section


namespace Witsenhausen.Numeric

theorem ceilQ_cast (q : ℚ) : ceilQ q = Nat.ceil (q:ℝ) := by
  have h (n : ℕ) : ceilQ q ≤ n ↔ (q:ℝ) ≤ n := by
    unfold ceilQ

    rw [Int.toNat_le, Rat.ceil_le_iff, Int.cast_natCast]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((h _).mpr (Nat.le_ceil _)) (Nat.ceil_le.mpr ((h _).mp le_rfl))

theorem params_B (k σ : ℚ) (p : ℕ) : (params k σ p).B = BParam σ := by
  change ceilQ (2+2*σ) = _
  rw [ceilQ_cast, BParam]
  push_cast
  rfl

theorem params_H (k σ : ℚ) (p : ℕ) : (params k σ p).H = HParam σ := by
  change ceilQ (2+2*σ+2*σ^2) = _
  rw [ceilQ_cast, HParam]
  push_cast
  rfl

theorem tolerance_cast (p : ℕ) : (tolerance p : ℝ) = stageEta p := by
  unfold tolerance stageEta
  push_cast
  rw [zpow_neg, zpow_natCast]
  ring

theorem exp_radius_le (R : ℕ) (he : Even R) :
    Real.exp (-((R:ℝ)^2)/4) ≤ 1 / 2^(R^2 / 4) := by
  have hcast : (R:ℝ)^2 / 4 = ((R^2 / 4:ℕ):ℝ) := by
    obtain ⟨n,hn⟩ := he
    rw [show R = 2*n by omega, mul_pow, show (2:ℕ)^2=4 by decide, Nat.mul_div_cancel_left _ (by decide)]
    push_cast
    ring
  rw [neg_div, hcast, Real.exp_neg, one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← mul_one (((R^2 / 4:ℕ):ℝ)), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

theorem radius_transfer (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    2 ≤ z.R ∧ 0 < z.T ∧
      2*(σ:ℝ)*z.R + Real.sqrt (DParam σ / (k:ℝ)) + 1 < z.T ∧
      (3*(k:ℝ)*(σ:ℝ)^2 + 2 * DParam σ + 54 * (z.T : ℝ)^2 +
        6 * (BParam σ : ℝ)^2 + 36) * Real.exp (-((z.R:ℝ)^2)/4) < stageEta p := by
  let z := params k σ p
  have hB : z.B = BParam σ := params_B k σ p
  have hD : ((riskBound z.B:ℕ):ℝ) = DParam σ := by
    rw [riskBound,hB,DParam]; push_cast; rfl
  have hR : 2 ≤ z.R ∧ Even z.R ∧ tailFactor k σ z.B z.T / 2^(z.R^2/4) < tolerance p := by
    have h := radius_spec k σ hk hs z.B p
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨ht,hq⟩ := (cutoff_le k σ hk hs z.B z.R z.T).mp le_rfl
  have ht' : 2*(σ:ℝ)*z.R+1 < z.T := by exact_mod_cast ht
  have hq' : DParam σ / (k:ℝ) < ((z.T:ℝ)-(2*(σ:ℝ)*z.R+1))^2 := by
    rw [← hD]; exact_mod_cast hq
  have ht0 : 0 < (z.T:ℝ) := lt_trans (by positivity) ht'
  refine ⟨hR.1, by exact_mod_cast ht0, ?_, ?_⟩
  · have h := (Real.sqrt_lt (by have := DParam_pos σ; positivity) (by linarith : 0 ≤ (z.T:ℝ)-(2*(σ:ℝ)*z.R+1))).mpr hq'
    linarith
  · have htail : (tailFactor k σ z.B z.T:ℝ) / 2^(z.R^2/4) < stageEta p := by
      rw [← tolerance_cast]; exact_mod_cast hR.2.2
    unfold tailFactor at htail
    push_cast at htail
    rw [hD, hB] at htail
    rw [div_eq_mul_one_div] at htail
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_radius_le z.R hR.2.1)
      (by have := DParam_pos σ; positivity)) htail

end Witsenhausen.Numeric

