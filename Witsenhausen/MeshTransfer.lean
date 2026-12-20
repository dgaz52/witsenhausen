module

public import Witsenhausen.NormIdentity
public import Witsenhausen.OrderBounds

@[expose] public section


namespace Witsenhausen.Numeric

private theorem dyadic_mesh (E : ℚ) (p : ℕ) :
    4*E*(1/2^(depth (4*E/tolerance p))) < tolerance p := by
  have h := (depth_spec (4*E/tolerance p) _).mp le_rfl
  rw [div_lt_iff₀ (by unfold tolerance; positivity), mul_comm _ (tolerance p)] at h
  rw [← div_eq_mul_one_div, div_lt_iff₀ (by positivity)]
  exact h

theorem mesh_transfer (k σ : ℚ) (_hk : 0 < k) (_hs : 0 < σ) (p H R T S W m : ℕ) :
    let K := K_bound (S:ℝ) m
    let b := denomFloor (H:ℝ) S
    let G := 2+K/b+K*(K+H)/b^2
    let E := 2*(k:ℝ)*(T+(σ:ℝ)*R)*(1+σ)+2*W*(1+2*G)
    4 * E * (rho k σ p H R T S W m : ℝ) < stageEta p := by
  let K := normBound S m
  let b := b0 H S
  let G := 2+K/b+K*(K+H)/b^2
  let E := 2*k*(T+σ*R)*(1+σ)+2*W*(1+2*G)
  have hq : 4*E*rho k σ p H R T S W m < tolerance p := dyadic_mesh E p
  have hη : (tolerance p : ℝ) = stageEta p := by
    unfold tolerance stageEta
    push_cast
    rw [zpow_neg, zpow_natCast]
    ring
  have hr : 4*(E:ℝ)*(rho k σ p H R T S W m : ℝ) < stageEta p := by
    rw [← hη]
    exact_mod_cast hq
  have hb : 0 < (b:ℝ) := by unfold b b0; positivity
  have hk : 0 ≤ (K:ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold K normBound tailK
    apply add_nonneg _ (by positivity)
    apply add_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro i _
    have hw : 0 ≤ weight i := by unfold weight; split <;> positivity
    positivity
  have hle : (b:ℝ) ≤ denomFloor H S := b0_le_denomFloor H S
  have hg : 2+K_bound S m / denomFloor H S+
      K_bound S m * (K_bound S m + H) / denomFloor H S ^ 2 ≤ (G:ℝ) := by
    unfold G
    push_cast
    rw [← normBound_cast]
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left hk hb hle))
      (div_le_div_of_nonneg_left (mul_nonneg hk (add_nonneg hk (Nat.cast_nonneg _)))
        (by positivity) (pow_le_pow_left₀ hb.le hle 2))
  apply lt_of_le_of_lt _ hr
  apply mul_le_mul_of_nonneg_right _ (by unfold rho; positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold E
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by norm_num))) (by positivity))

end Witsenhausen.Numeric
