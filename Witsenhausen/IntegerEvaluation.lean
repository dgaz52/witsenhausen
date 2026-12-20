module

public import Witsenhausen.BitBudget

@[expose] public section


namespace Witsenhausen.Numeric
open ScoreBits

/-- Multiplication on a row with a specified multiplier register. -/
def schoolRow (z : Params) (k σ : ℚ) (w : ℕ) (r : RectIdx z.m z.l)
    (i : Fin z.cells) (j : Fin z.actions) : ℕ :=
  let a := adaptiveData z k σ
  Bits.school w (tag z.d (a.a i j)) (2^z.d) +
    ∑ v, Bits.school w (tag z.d (a.w v)) (tag z.d (a.h r j v))

theorem schoolRow_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    ∀ r i j, schoolRow z k σ (2*z.d+1) r i j = rowTag z k σ r i j := by
  intro z r i j
  have hc : EntryCap z k σ (2^(2*z.d)) := entry_cap k σ hk hs p
  have h : 2^(2*z.d) < (2:ℕ)^(2*z.d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have ht : 2^z.d ≤ (2:ℕ)^(2*z.d) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold schoolRow rowTag
  dsimp only
  rw [Bits.school_eq _ _ _ (ht.trans_lt h)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun v _ =>
    Bits.school_eq _ _ _ ((hc.h r j v).trans_lt h))

def schoolTest (z : Params) (k σ : ℚ) (p w : ℕ) (r : RectIdx z.m z.l) : Bool :=
  Bits.cmp w (Bits.school (p+3) (scoreTag z k σ r) (2^(p+2)))
    (Bits.school (p+3) (valueTag z k σ) (2^(p+2)) + 2^(3*z.d))

theorem schoolTest_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ D : ℕ, ∀ p : ℕ, let z := params k σ p
      ∀ r, schoolTest z k σ p (D*(p+1)) r = RationalTables.pass (adaptiveData z k σ) p r := by
  obtain ⟨C,h⟩ := score_growth k σ hk hs
  obtain ⟨E,hE⟩ := mesh_growth k σ hk hs
  let D := C+3*E+5
  refine ⟨D, ?_⟩
  intro p z r
  rw [← pass_tag]
  unfold schoolTest passTag
  have hp : 2^(p+2) < (2:ℕ)^(p+3) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Bits.school_eq _ _ _ hp, Bits.school_eq _ _ _ hp]
  have hd : z.d ≤ E*(p+1) := (hE p).2.2
  let n := (C+3*E+3)*(p+1)
  have hmul (x : ℕ) (hx : x ≤ 2^(C*(p+1))) : x * 2^(p+2) ≤ 2^n := by
    refine (Nat.mul_le_mul_right _ hx).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold n
    nlinarith
  have h₁ := hmul _ ((h p).2.1 r)
  have h₂ := hmul _ (h p).2.2
  have h₃ : 2^(3*z.d) ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by unfold n; nlinarith)
  have h₄ : 2^(n+1) < (2:ℕ)^(D*(p+1)) :=
    Nat.pow_lt_pow_right (by decide) (by unfold D n; nlinarith)
  rw [pow_succ] at h₄
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold z at *
  exact Bits.cmp_spec _ _ _ (by omega) (by omega)

end Witsenhausen.Numeric


