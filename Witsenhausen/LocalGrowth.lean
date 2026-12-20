module

public import Witsenhausen.ConcreteSearchBound

@[expose] public section


/-! # Local parameter growth and polynomial local charges

The charge is a numerical majorant, independent of a particular implementation
of bit arithmetic. All stages through p are included. -/
namespace Witsenhausen.Numeric

/-- Largest candidate half-radius in the executable bounded scan. -/
def radiusCap (k σ : ℚ) (B p : ℕ) : ℕ :=
  1 + (depth (ratio k σ B p 1) + 2)

/-- Largest candidate order, including the starting Taylor threshold. -/
def orderCap (H S W p : ℕ) : ℕ :=
  let a := 64*(S+1)^2
  a + (2*depth (orderFactor H S W p a)+8)

theorem radius_cap_growth (k σ : ℚ) (B p : ℕ) :
    radiusCap k σ B p ≤ radiusCap k σ B 0 + p := by
  have hf : ratio k σ B p 1 = ratio k σ B 0 1 * 2^p := by
    unfold ratio tolerance
    simp only [pow_zero, div_eq_mul_inv, one_mul, inv_inv, mul_one, mul_assoc]
  have hd : depth (ratio k σ B p 1) ≤ depth (ratio k σ B 0 1) + p := by
    rw [depth_spec, hf, pow_add]
    exact mul_lt_mul_of_pos_right ((depth_spec _ _).mp le_rfl) (by positivity)
  unfold radiusCap
  omega

theorem order_cap_growth (H S W p : ℕ) :
    orderCap H S W p ≤ indexBudget H S W p := by
  have hf := (depth_spec _ _).mpr (factor_growth H S W p _ le_rfl)
  unfold orderCap indexBudget
  dsimp
  omega

def inputSize (k σ : ℚ) : ℕ := k.num.natAbs + k.den + σ.num.natAbs + σ.den

/-- All nongrid parameters, including both upper search cutoffs. -/
def coreSize (k σ : ℚ) (p : ℕ) : ℕ :=
  let z := params k σ p
  1 + inputSize k σ + p + z.B + z.H + z.R + z.T + z.S + z.W +
    z.m + z.l + z.d + radiusCap k σ z.B p + orderCap z.H z.S z.W p

theorem core_linear (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ D : ℕ, ∀ p : ℕ, coreSize k σ p ≤ D*(p+1) := by
  obtain ⟨E,hE⟩ := mesh_growth k σ hk hs
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  let G := growthConstant k σ B H
  let A := 3 + inputSize k σ + B + H + radiusCap k σ B 0
  refine ⟨A + 8*G + E, fun p => ?_⟩
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  let S := T+R
  let W := 3*T+2*R+B+1
  let m := order H S W p
  have hG : indexBudget H S W p ≤ G*(p+1) := budget_growth k σ hk hs B H p
  have hm : m + 1 ≤ G*(p+1) := (index_bounds H S W p).1.trans hG
  have hl : digits H S W p m ≤ G*(p+1) := (index_bounds H S W p).2.trans hG
  have ho := (order_cap_growth H S W p).trans hG
  have hr := radius_cap_growth k σ B p
  have hd := (hE p).2.2
  have hW : W ≤ G*(p+1) := by
    unfold indexBudget factorExponent at hG
    omega
  have hA : 1+inputSize k σ+p+B+H+radiusCap k σ B p ≤ A*(p+1) := by
    have h : 2*p ≤ A*p := Nat.mul_le_mul_right p (by omega)
    rw [mul_add, mul_one]
    omega
  change 1+inputSize k σ+p+B+H+R+T+S+W+m+digits H S W p m+(params k σ p).d+
    radiusCap k σ B p+orderCap H S W p ≤ _
  rw [add_mul, add_mul, mul_assoc 8 G]
  omega

/-- Local charge argument. It also includes both grid cardinalities and the
chosen local numerical expansion degree q. -/
def localSize (k σ : ℚ) (p q : ℕ) : ℕ :=
  coreSize k σ p + (params k σ p).nu + (params k σ p).nt + q

theorem local_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (C : ℕ) :
    ∃ F : ℕ, ∀ p q : ℕ, q ≤ C*(p+1)^2 → localSize k σ p q ≤ 2^(F*(p+1)^2) := by
  obtain ⟨D,hD⟩ := core_linear k σ hk hs
  obtain ⟨E,hE⟩ := mesh_growth k σ hk hs
  refine ⟨D+E+C+2, fun p q hq => ?_⟩
  let A := (D+E+C)*(p+1)^2
  have he : 2^(E*(p+1)) ≤ 2^A := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul (by omega : E ≤ D+E+C) (by nlinarith)
  have hd : coreSize k σ p ≤ 2^A := by
    apply le_trans _ (Nat.lt_two_pow_self (n:=A)).le
    exact (hD p).trans (Nat.mul_le_mul (by omega : D ≤ D+E+C) (by nlinarith))
  have hq' : q ≤ 2^A :=
    (hq.trans (Nat.mul_le_mul_right _ (by omega : C ≤ D+E+C))).trans Nat.lt_two_pow_self.le
  have hu := (hE p).1.trans he
  have ht := (hE p).2.1.trans he
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show A+2 ≤ (D+E+C+2)*(p+1)^2 by unfold A; rw [add_mul _ 2]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _))
  rw [pow_add, show (2:ℕ)^2=4 by decide]
  unfold localSize
  omega

end Witsenhausen.Numeric



namespace Witsenhausen.Numeric

/-- Uniform bound on the budget for any prescribed polynomial local charge.
The maximum is taken over every earlier stage, with expansion degree allowed
to vary from stage to stage. -/
theorem polynomial_local_budget (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (C a b : ℕ) :
    ∃ K : ℕ, ∀ q price : ℕ → ℕ,
      (∀ s, q s ≤ C*(s+1)^2) →
      (∀ s, price s ≤ a * (localSize k σ s (q s))^b) →
      ∀ p, concreteBudget k σ p (maxH price p) ≤ 2^(K*(p+1)^2) := by
  obtain ⟨F,hF⟩ := local_growth k σ hk hs C
  obtain ⟨K,hK⟩ := search_budget_bound k σ hk hs (a+F*b)
  refine ⟨K, fun q price hq hp p => hK p _ (Finset.sup_le fun s hs' => ?_)⟩
  have hsp := Nat.le_of_lt_succ (Finset.mem_range.mp hs')
  have hpow := Nat.pow_le_pow_left (Nat.succ_le_succ hsp) 2
  apply le_trans (hp s)
  apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=a)).le
    (Nat.pow_le_pow_left (hF s _ (hq s)) b))
  rw [← pow_mul, ← pow_add, add_mul a, mul_right_comm F]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add
    (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ hpow))

/-- Unconditional, explicit polynomial price envelope. -/
theorem polynomial_charge_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (C a b : ℕ) :
    ∃ K : ℕ, ∀ p, concreteBudget k σ p
      (maxH (fun s => a * (localSize k σ s (C*(s+1)^2))^b) p) ≤ 2^(K*(p+1)^2) := by
  obtain ⟨K,h⟩ := polynomial_local_budget k σ hk hs C a b
  exact ⟨K, h (fun s => C*(s+1)^2) _ (fun _ => le_rfl) (fun _ => le_rfl)⟩

end Witsenhausen.Numeric
