module

public import Witsenhausen.AdaptiveSolver

@[expose] public section


/-! # Fixed-denominator integer arithmetic for adaptive table scores -/
namespace Witsenhausen.Numeric.ScoreBits
open RationalTables

def tag (d : ℕ) (x : ℚ) : ℕ := ⌊x * 2^d⌋₊

theorem tag_lower (d : ℕ) (x : ℚ) :
    (tag d (DyadicRounding.lower d x) : ℚ) = DyadicRounding.lower d x * 2^d := by
  unfold tag DyadicRounding.lower
  rw [max_mul_of_nonneg _ _ (by positivity), zero_mul,
    div_mul_cancel₀ _ (by positivity)]
  let a := ⌊x * 2^d⌋
  have h : max (0:ℚ) (a:ℚ) = (a.toNat:ℚ) := by
    exact_mod_cast (show max (0:ℤ) a = (a.toNat:ℤ) by omega)
  rw [h, Nat.floor_natCast]

variable (z : Params) (k σ : ℚ)

local notation "d₀" => adaptiveData z k σ

theorem weight_tag (i : Fin z.cells) :
    (tag z.d ((d₀).w i):ℚ) = (d₀).w i * 2^z.d :=
  tag_lower _ _

theorem effort_tag (i : Fin z.cells) (j : Fin z.actions) :
    (tag z.d ((d₀).a i j):ℚ) = (d₀).a i j * 2^z.d :=
  tag_lower _ _

theorem noise_tag (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells) :
    (tag z.d ((d₀).h r j i):ℚ) = (d₀).h r j i * 2^z.d :=
  tag_lower _ _

def rowTag (r : RectIdx z.m z.l) (i : Fin z.cells) (j : Fin z.actions) : ℕ :=
  tag z.d ((d₀).a i j) * 2^z.d +
    ∑ q, tag z.d ((d₀).w q) * tag z.d ((d₀).h r j q)

theorem row_tag (r : RectIdx z.m z.l) (i : Fin z.cells) (j : Fin z.actions) :
    (rowTag z k σ r i j : ℚ) = row d₀ r i j * 2^(2*z.d) := by
  unfold rowTag row
  push_cast
  simp only [weight_tag, effort_tag, noise_tag]
  rw [add_mul, Finset.sum_mul, two_mul, pow_add]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun q _ => by ring

def scoreTag (r : RectIdx z.m z.l) : ℕ :=
  ∑ i, tag z.d ((d₀).w i) * rowTag z k σ r i (policy d₀ r i)

theorem score_tag (r : RectIdx z.m z.l) :
    (scoreTag z k σ r : ℚ) = score d₀ r * 2^(3*z.d) := by
  rw [scoreTag, score_eq, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, weight_tag, row_tag, show 3*z.d = z.d+2*z.d by omega, pow_add]
  ring

def valueTag : ℕ :=
  Finset.univ.inf' (rectIdx_univ_nonempty z.m z.l) (scoreTag z k σ)

theorem value_tag :
    (valueTag z k σ : ℚ) = value d₀ * 2^(3*z.d) := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' (rectIdx_univ_nonempty z.m z.l) (score d₀)
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' (rectIdx_univ_nonempty z.m z.l) (scoreTag z k σ)
  unfold valueTag value
  apply le_antisymm
  · rw [hr, ← score_tag]
    exact_mod_cast Finset.inf'_le (scoreTag z k σ) (Finset.mem_univ r)
  · rw [hs, score_tag]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ s)) (by positivity)

def passTag (p : ℕ) (r : RectIdx z.m z.l) : Bool :=
  decide (scoreTag z k σ r * 2^(p+2) ≤ valueTag z k σ * 2^(p+2) + 2^(3*z.d))

private theorem pass_iff (x y : ℚ) (p d : ℕ) :
    x*2^d*2^(p+2) ≤ y*2^d*2^(p+2)+2^d ↔ x ≤ y + 8*((2:ℚ)^(-(p:ℤ))/32) := by
  have hp : (0:ℚ) < 2^(p+2) := by positivity
  rw [zpow_neg, zpow_natCast, show 8*(((2:ℚ)^p)⁻¹ / 32) = 1 / 2^(p+2) by rw [pow_add]; ring]
  rw [← sub_le_iff_le_add', ← sub_le_iff_le_add', le_div_iff₀ hp]
  rw [show x * 2^d * 2^(p+2) - y * 2^d * 2^(p+2) =
      2^d * ((x-y)*2^(p+2)) by ring]
  simpa only [mul_one] using (show 2^d * ((x-y)*2^(p+2)) ≤ 2^d * (1:ℚ) ↔
    (x-y)*2^(p+2) ≤ 1 from mul_le_mul_iff_right₀ (by positivity))

theorem pass_tag (p : ℕ) (r : RectIdx z.m z.l) :
    passTag z k σ p r = pass d₀ p r := by
  unfold passTag pass
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, ← Nat.cast_le (α := ℚ)]
  push_cast
  rw [score_tag, value_tag]
  exact pass_iff _ _ _ _

structure EntryCap (M : ℕ) : Prop where
  w : ∀ i, tag z.d ((d₀).w i) ≤ M
  a : ∀ i j, tag z.d ((d₀).a i j) ≤ M
  h : ∀ r j i, tag z.d ((d₀).h r j i) ≤ M

def rowCap (M : ℕ) := M * 2^z.d + z.cells * (M*M)
def scoreCap (M : ℕ) := z.cells * (M * rowCap z M)

variable {M : ℕ}
theorem row_bound (h : EntryCap z k σ M) (r : RectIdx z.m z.l) (i : Fin z.cells)
    (j : Fin z.actions) : rowTag z k σ r i j ≤ rowCap z M := by
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (h.a i j))
  exact (Finset.sum_le_sum (s := Finset.univ) fun q _ =>
    Nat.mul_le_mul (h.w q) (h.h r j q)).trans (by simp)

theorem score_bound (h : EntryCap z k σ M) (r : RectIdx z.m z.l) :
    scoreTag z k σ r ≤ scoreCap z M := by
  unfold scoreTag scoreCap
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Nat.mul_le_mul (h.w i) (row_bound z k σ h r i (policy d₀ r i))).trans (by simp)

theorem value_bound (h : EntryCap z k σ M) : valueTag z k σ ≤ scoreCap z M := by
  obtain ⟨r,hr⟩ := rectIdx_univ_nonempty z.m z.l
  exact (Finset.inf'_le _ hr).trans (score_bound z k σ h r)

theorem cap_bits (e : ℕ) (he : z.d ≤ e) (hn : z.cells ≤ 2^e) (hm : M ≤ 2^e) :
    rowCap z M ≤ 2^(3*e+1) ∧ scoreCap z M ≤ 2^(5*e+1) := by
  have hr : rowCap z M ≤ 2^(3*e+1) := by
    unfold rowCap
    calc
      _ ≤ 2^e * 2^e + 2^e * (2^e * 2^e) :=
        Nat.add_le_add (Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) he))
          (Nat.mul_le_mul hn (Nat.mul_le_mul hm hm))
      _ ≤ 2^(3*e) + 2^(3*e) := by
        simp only [← pow_add]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [pow_succ, mul_two]
  refine ⟨hr, ?_⟩
  apply (Nat.mul_le_mul hn (Nat.mul_le_mul hm hr)).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Witsenhausen.Numeric.ScoreBits
