module

public import Witsenhausen.NoisePrecision
public import Witsenhausen.MassPrecision

@[expose] public section

namespace Witsenhausen.Numeric
open RationalTables

def adaptiveData (z : Params) (k σ : ℚ) :
    Data z.cells z.actions z.m z.l :=
  ⟨by unfold Params.actions; omega,
    fun i => massEntry z.R i z.d,
    fun i j => DyadicRounding.lower z.d (k * (mid z.T j - σ * mid z.R i)^2),
    fun r j i =>
      let t := mid z.T j
      let v := mid z.R i
      let q := noiseDegree z.B z.H r t v z.d
      DyadicRounding.lower z.d (noiseLoss z.B z.H r t v q).1⟩

def adaptiveStage (k σ : ℚ) (p : ℕ) : Stage :=
  ⟨_,_,_,_, adaptiveData (params k σ p) k σ⟩

/-- Finite rational cost and policy description. Use k, σ > 0 and p ≥ 1. -/
def solve (k σ : ℚ) (p : ℕ) : Answer :=
  let z := params k σ p
  solveTables (adaptiveStage k σ) z.B z.H z.R z.T p

def Answer.firstState (a : Answer) (σ x : ℚ) : ℚ :=
  let u := x / σ
  if |u| > a.R then 0 else
    let i := ⌈(u+a.R)*a.rows.length/(2*a.R)⌉₊ - 1
    a.rows[i]?.getD 0

def Answer.secondControl (a : Answer) (y : ℚ) (q : ℕ) : ℚ × ℚ :=
  let b := decoder a.B a.H a.rectangle y q
  (-b.2, -b.1)

theorem secondControl_spec (a : Answer) (y : ℚ) (q : ℕ) :
    let u := -g_c a.B a.H (repCode a.m a.l a.rectangle) y
    ((a.secondControl y q).1 : ℝ) ≤ u ∧ u ≤ ((a.secondControl y q).2 : ℝ) := by
  have e := decoder_spec a.B a.H a.rectangle y q
  simpa only [Answer.secondControl, Rat.cast_neg, neg_le_neg_iff] using And.intro e.2 e.1
theorem adaptive_entries (z : Params) (k σ : ℚ) (hk : 0 < k) 
     (i : Fin z.cells) :
    let d := adaptiveData z k σ
    Accurate (stdGauss.real (Set.Ioc ((mid z.R i - z.R / (z.cells:ℚ) : ℚ):ℝ)
      ((mid z.R i + z.R / (z.cells:ℚ) : ℚ):ℝ))) (d.w i) z.d ∧
    ∀ j : Fin z.actions,
      Accurate ((k:ℝ) * ((mid z.T j:ℝ) - σ * (mid z.R i:ℝ))^2) (d.a i j) z.d ∧
      ∀ r : RectIdx z.m z.l,
        Accurate (((mid z.T j:ℝ) - g_c z.B z.H (repCode z.m z.l r)
          ((mid z.T j:ℝ) + (mid z.R i:ℝ)))^2) (d.h r j i) z.d := by
  refine ⟨massEntry_spec z.R i z.d, ?_⟩
  intro j
  constructor
  · let a := k * (mid z.T j - σ * mid z.R i)^2
    have ha : 0 ≤ a := by unfold a; positivity
    have h := DyadicRounding.lower_spec (d := z.d) (a := a) (b := a)
      (Rat.cast_nonneg.mpr ha) le_rfl le_rfl (by rw [sub_self]; positivity)
    simpa only [Accurate, adaptiveData, a, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub] using h
  · intro r
    let q := noiseDegree z.B z.H r (mid z.T j) (mid z.R i) z.d
    have h := noiseLoss_spec z.B z.H r (mid z.T j) (mid z.R i) q
    exact DyadicRounding.lower_spec (sq_nonneg _) h.1 h.2 (narrow_lt (noiseDegree_spec z.B z.H r (mid z.T j) (mid z.R i) z.d q le_rfl))
end Witsenhausen.Numeric


