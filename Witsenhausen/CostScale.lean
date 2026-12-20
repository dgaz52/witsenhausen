module

public import Witsenhausen.NoiseGrowth
public import Witsenhausen.LocalGrowth
public import Witsenhausen.ExecutableSolution

@[expose] public section


namespace Witsenhausen.Numeric
open RationalTables

/-- Maximum degree among the actual mass and loss evaluations. -/
def degreeMax (z : Params) : ℕ :=
  Finset.univ.sup fun i : Fin z.cells =>
    max (massDegree (mid z.R i - z.R/(z.cells:ℚ)) (mid z.R i + z.R/(z.cells:ℚ)) z.d)
      (Finset.univ.sup fun j : Fin z.actions =>
        Finset.univ.sup fun r : RectIdx z.m z.l =>
          noiseDegree z.B z.H r (mid z.T j) (mid z.R i) z.d)

theorem degreeMax_linear (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p, degreeMax (params k σ p) ≤ C*(p+1) := by
  obtain ⟨C,h⟩ := adaptive_degrees_linear k σ hk hs
  exact ⟨C, fun p => Finset.sup_le fun i _ => max_le (h p i).1
    (Finset.sup_le fun j _ => Finset.sup_le fun r _ => (h p i).2 j r)⟩

/-- Size parameter for a padded implementation. The grid counts are charged at
their full cardinality here, not merely at the length of an index. -/
def scale (k σ : ℚ) (p : ℕ) :=
  localSize k σ p (degreeMax (params k σ p))

theorem scale_pos (k σ : ℚ) (p : ℕ) : 0 < scale k σ p := by
  unfold scale localSize coreSize
  dsimp only
  omega

theorem scale_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ E : ℕ, ∀ p, scale k σ p ≤ 2^(E*(p+1)) := by
  obtain ⟨C,hC⟩ := degreeMax_linear k σ hk hs
  obtain ⟨D,hD⟩ := core_linear k σ hk hs
  obtain ⟨A,hA⟩ := mesh_growth k σ hk hs
  refine ⟨C+D+A+2, fun p => ?_⟩
  let n := (C+D+A)*(p+1)
  have h₁ := (hC p).trans (Nat.mul_le_mul_right (p+1) (show C ≤ C+D+A by omega))
  have h₂ := (hD p).trans (Nat.mul_le_mul_right (p+1) (show D ≤ C+D+A by omega))
  have he : 2^(A*(p+1)) ≤ 2^n := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right (p+1) (by omega))
  have hu := (hA p).1.trans he
  have ht := (hA p).2.1.trans he
  have h := Nat.lt_two_pow_self (n:=n)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n+2 ≤ (C+D+A+2)*(p+1) by unfold n; rw [add_mul _ 2]; omega))
  rw [pow_add, show (2:ℕ)^2=4 by decide]
  unfold scale localSize
  unfold n at *
  omega

end Witsenhausen.Numeric
