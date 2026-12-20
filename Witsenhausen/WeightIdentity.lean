module

public import Witsenhausen.CodeDiscretization

@[expose] public section


namespace Witsenhausen

/-- Computing the integer ceiling of the square root without real arithmetic. -/
theorem ceil_sqrt_nat_eq {j : ℕ} (hj : j ≠ 0) :
    ⌈Real.sqrt j⌉₊ = Nat.sqrt (j-1) + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [Nat.succ_sub_one, Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one]
  constructor
  · rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast Nat.sqrt_mul_sqrt_lt_succ' n
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by exact_mod_cast Nat.lt_succ_sqrt' n⟩

def weightRat (j : ℕ) : ℚ :=
  if j = 0 then 1 else (4 / ((Nat.sqrt (j-1)+1 : ℕ) : ℚ)) ^ j

@[simp] theorem weightRat_cast (j : ℕ) : (weightRat j : ℝ) = weightD j := by
  unfold weightRat weightD
  split_ifs with hj
  · simp
  · rw [ceil_sqrt_nat_eq hj]
    push_cast
    rfl

def repCoordRat (l : ℕ) (idx : Fin (2^l)) : ℚ :=
  -1 + (2 * (idx.val : ℚ) + 1) / (2 : ℚ)^l

@[simp] theorem repCoordRat_cast (l : ℕ) (idx : Fin (2^l)) :
    (repCoordRat l idx : ℝ) = repCoord l idx := by
  simp [repCoordRat, repCoord, div_eq_mul_inv]

def repCodeRat (m l : ℕ) (r : RectIdx m l) (j : ℕ) : ℚ :=
  if h : j < m + 1 then repCoordRat l (r ⟨j,h⟩) else 0

@[simp] theorem repCodeRat_cast (m l : ℕ) (r : RectIdx m l) (j : ℕ) :
    (repCodeRat m l r j : ℝ) = repCode m l r j := by
  unfold repCodeRat repCode
  split <;> simp

end Witsenhausen


