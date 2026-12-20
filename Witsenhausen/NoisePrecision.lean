module

public import Witsenhausen.VerifiedEntries
public import Witsenhausen.NoiseWidth
public import Witsenhausen.GaussianWidth

@[expose] public section


namespace Witsenhausen.Numeric

/-- A rational lower bound on half of the exponential floor. -/
def halfFloor (x : ℚ) : ℚ := 1 / (2 * 3^⌈x⌉₊)

theorem halfFloor_pos (x : ℚ) : 0 < halfFloor x := by unfold halfFloor; positivity

theorem halfFloor_le (x : ℚ) : 2 * (halfFloor x : ℝ) ≤ Real.exp (-(x:ℝ)) := by
  have e : Real.exp (x:ℝ) ≤ 3^⌈x⌉₊ := by
    have h : (x:ℝ) ≤ (⌈x⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil x
    apply (Real.exp_le_exp.mpr h).trans
    rw [← mul_one (⌈x⌉₊:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  unfold halfFloor
  push_cast
  rw [Real.exp_neg, ← one_div, show (2:ℝ) * (1 / (2 * 3^⌈x⌉₊)) = 1 / 3^⌈x⌉₊ by ring]
  exact one_div_le_one_div_of_le (Real.exp_pos _) e

def noiseDegree {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (t v : ℚ) (d : ℕ) : ℕ :=
  let x := (H:ℚ) * (1 + |t+v|)
  let L := 2 * |t+v| + B
  let C := 2 * (|t|+L) * (|derivPoly r (t+v)| / (halfFloor x)^2)
  max ⌈6*x⌉₊ (DyadicRounding.precision (min (halfFloor x) ((1 / 2^d) / (C+1))))

theorem noiseDegree_spec {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (t v : ℚ)
    (d q : ℕ) (hq : noiseDegree B H r t v d ≤ q) :
    narrow d (noiseLoss B H r t v q) = true := by
  let x := (H:ℚ) * (1 + |t+v|)
  let L := 2 * |t+v| + B
  let D := derivPoly r (t+v)
  let a := halfFloor x
  let C := 2 * (|t|+L) * (|D| / a^2)
  let tol := min a ((1 / 2^d) / (C+1))
  have ha : 0 < a := halfFloor_pos x
  have hl : 0 ≤ L := by unfold L; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  have ht : 0 < tol := by unfold tol; positivity
  change max ⌈6*x⌉₊ (DyadicRounding.precision tol) ≤ q at hq
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  have hdeg : 6*x ≤ (↑(2*q+1 : ℕ) : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hx : 0 ≤ x := by unfold x; positivity
  let b := expNegBounds x q
  have hw : b.2 - b.1 < tol := by
    refine (expNegBounds_width x q hx hdeg).trans_lt (lt_of_le_of_lt ?_
      (DyadicRounding.precision_spec ht).1)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hsmall,htarget⟩ := lt_min_iff.mp hw
  have e := expNegBounds_spec x hx q
  have hb : b.1 ≤ b.2 := Rat.cast_le (K := ℝ) |>.mp (e.1.trans e.2)
  have hlow : 2*a ≤ b.2 := by exact_mod_cast (halfFloor_le x).trans e.2
  have hlo : a ≤ b.1 := by linarith
  have hp := ha.trans_le hlo
  have hw' := noise_width t L (poly r (t+v)) D hl hp hb
  have hnoise : decoder B H r (t+v) q = quotientBounds L (poly r (t+v)) D b.1 b.2 := by
    change (if 0 < b.1 then quotientBounds L (poly r (t+v)) D b.1 b.2 else (-L,L)) = _
    exact ite_eq_left hp
  apply decide_eq_true
  constructor
  · have hs := noiseLoss_spec B H r t v q
    exact (Rat.cast_le (K := ℝ)).mp (hs.1.trans hs.2)
  · unfold noiseLoss
    rw [hnoise]
    apply le_trans hw' _ |>.trans_lt
    · exact (lt_div_iff₀ (by positivity)).mp htarget
    · rw [mul_comm (b.2-b.1)]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hb)
      refine le_trans ?_ (show C ≤ C+1 by linarith)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ ha.le hlo 2))
        (by positivity)

end Witsenhausen.Numeric

