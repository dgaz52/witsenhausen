module

public import Witsenhausen.BitSchedule

@[expose] public section


/-!
# Bit budget of the padded enumeration

One outer pass writes the selected policy. Each earlier pass tests a
prefix. A pass charges all stages through p, even on early rejection.
Within a stage we charge every rectangle and one additional candidate.
The elementary work unit is the padded rational operation in BitPrimitives.
The model includes repeated table construction rather than a cache.
-/

namespace Witsenhausen.Numeric

/-- Work slots for a scalar formula with n bounding the indices, precision,
cutoff search lengths and Taylor degrees. Powers and factorials are expanded
by successive products. Count the two endpoints separately. -/
def formulaSlots (n : ℕ) : ℕ :=
  let degree := 4*n + 8
  let power := 2 * degree + 2
  let term := 8 * power + 32
  let series := (degree + 1) * (term + 2)
  let gaussian := 16 * series + 8 * power + 128
  let polynomial := (n+1) * (term + 8)
  let loss := 8 * polynomial + 4 * series + 16 * power + 256
  let cutoffs := (n+1) * (8 * polynomial + 8 * (n+1)^2 + 256)
  let indexing := 64*(n+1)^2
  cutoffs + 2*gaussian + 2*loss + indexing + 256

def operandBits (n : ℕ) := formulaSlots n * (n+1)

def slotCost (n : ℕ) := formulaSlots n * primitiveCost (operandBits n)

/-- Every bounded formula fits the common arithmetic workspace. -/
theorem slot_fits (n : ℕ) (e : Bits.Formula n) (h : e.size ≤ formulaSlots n) :
    e.eval.fits (operandBits n) ∧ e.charge (operandBits n) ≤ slotCost n := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (n+1) h)
  refine ⟨⟨e.width.1.trans_le hp, e.width.2.trans_le hp⟩, ?_⟩
  have aux (f : Bits.Formula n) : f.charge (operandBits n) ≤ f.size * primitiveCost (operandBits n) := by
    induction f with
    | leaf => simp [Bits.Formula.charge]
    | node _ _ _ ha hb =>
      rw [Bits.Formula.charge, Bits.Formula.size, add_mul, add_mul, one_mul]
      exact Nat.add_le_add (Nat.add_le_add ha hb) le_rfl
  exact (aux e).trans (Nat.mul_le_mul_right _ h)

theorem slots_bound (n : ℕ) (hn : 0 < n) : formulaSlots n ≤ 2^18*n^3 := by
  unfold formulaSlots
  dsimp only
  have a : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
  have b : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have c : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  linarith

theorem slotCost_bound (n : ℕ) (hn : 0 < n) : slotCost n ≤ 2^154*n^27 := by
  have h := slots_bound n hn
  have hw : operandBits n + 1 ≤ 2^20*n^4 := by
    have h' := Nat.mul_le_mul h (show n+1 ≤ 2*n by omega)
    have h1 : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
    unfold operandBits
    linarith
  calc
    slotCost n ≤ (2^18*n^3)*(2^16*(2^20*n^4)^6) :=
      Nat.mul_le_mul h ((primitiveCost_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)))
    _ = _ := by ring

/-- Padded bit budget of the search with one additional pass for the answer. -/
def bitBudget (k σ : ℚ) (p : ℕ) :=
  let visits := (counted k σ p).2
  let U := maxH (fun q => (params k σ q).cells) p
  let T := maxH (fun q => (params k σ q).actions) p
  let price := maxH (fun q => slotCost (scale k σ q)) p
  Search.budget (visits+1) p (rectangleMax k σ p) U T price

theorem bitBudget_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p : ℕ, bitBudget k σ p ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := degreeMax_linear k σ hk hs
  obtain ⟨K,hK⟩ := polynomial_local_budget k σ hk hs C (2^154) 27
  have h := hK (fun s => degreeMax (params k σ s)) (fun s => slotCost (scale k σ s))
    (fun s => (hC s).trans (Nat.mul_le_mul_left _ (by nlinarith)))
    (fun s => slotCost_bound _ (scale_pos k σ s))
  refine ⟨K+1, fun p => ?_⟩
  have hv : (counted k σ p).2 + 1 ≤ 2 * 2^prefixLength k σ p := by
    have := visits_bound k σ p
    have : 0 < 2^prefixLength k σ p := by positivity
    omega
  calc
    bitBudget k σ p ≤ 2 * concreteBudget k σ p (maxH (fun s => slotCost (scale k σ s)) p) := by
      unfold bitBudget concreteBudget Search.budget Params.cells Params.actions
      dsimp only
      simp only [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv))))
    _ ≤ 2 * 2^(K*(p+1)^2) := Nat.mul_le_mul_left 2 (h p)
    _ ≤ 2^((K+1)*(p+1)^2) := by
      rw [add_mul, one_mul, pow_add, mul_comm 2]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by positivity) _)

theorem bitBudget_positive_precision (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p : ℕ, 1 ≤ p → bitBudget k σ p ≤ 2^(K*p^2) := by
  obtain ⟨K,h⟩ := bitBudget_bound k σ hk hs
  refine ⟨K*4, fun p hp => (h p).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left K (by nlinarith)

end Witsenhausen.Numeric

