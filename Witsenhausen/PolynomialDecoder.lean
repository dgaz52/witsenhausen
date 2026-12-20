module

public import Witsenhausen.WeightIdentity

@[expose] public section


namespace Witsenhausen.Numeric

/-- The polynomial associated to the representative of a bit rectangle. -/
def poly {m l : ℕ} (r : RectIdx m l) (y : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (m+1), weightRat j * repCodeRat m l r j * y ^ j

/-- Formal derivative of the representative polynomial, evaluated exactly. -/
def derivPoly {m l : ℕ} (r : RectIdx m l) (y : ℚ) : ℚ :=
  ∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℚ) * weightRat (j+1) *
    repCodeRat m l r (j+1) * y ^ j

@[simp] theorem poly_cast {m l : ℕ} (r : RectIdx m l) (y : ℚ) :
    (poly r y : ℝ) = A_c (repCode m l r) (y : ℝ) := by
  simp only [poly, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, weightRat_cast,
    repCodeRat_cast, A_c]
  symm
  refine tsum_eq_sum (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  simp [repCode, hj]

@[simp] theorem derivPoly_cast {m l : ℕ} (r : RectIdx m l) (y : ℚ) :
    (derivPoly r y : ℝ) = A_c_deriv (repCode m l r) (y : ℝ) := by
  simp only [derivPoly, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    weightRat_cast, repCodeRat_cast, A_c_deriv]
  symm
  refine tsum_eq_sum (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  simp [repCode, hj]

end Witsenhausen.Numeric
