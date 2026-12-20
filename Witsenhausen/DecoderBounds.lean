module

public import Witsenhausen.PolynomialDecoder
public import Witsenhausen.Compactness

@[expose] public section


namespace Witsenhausen.Numeric

def clipped (L x : ℚ) : ℚ := max (-L) (min L x)

/-- Endpoint evaluation handles either sign of the derivative D. -/
def quotientBounds (L A D lo hi : ℚ) : ℚ × ℚ :=
  (clipped L (min (D / max lo A) (D / max hi A)),
   clipped L (max (D / max lo A) (D / max hi A)))

private theorem div_endpoints (D : ℝ) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) : min (D/a) (D/c) ≤ D/b ∧ D/b ≤ max (D/a) (D/c) := by
  have hb := ha.trans_le hab
  rcases le_total 0 D with hd | hd
  · exact ⟨min_le_of_right_le (div_le_div_of_nonneg_left hd hb hbc),
      le_max_of_le_left (div_le_div_of_nonneg_left hd ha hab)⟩
  · have h₁ := div_le_div_of_nonneg_left (neg_nonneg.mpr hd) ha hab
    have h₂ := div_le_div_of_nonneg_left (neg_nonneg.mpr hd) hb hbc
    simp only [neg_div, neg_le_neg_iff] at h₁ h₂
    exact ⟨min_le_of_left_le h₁, le_max_of_le_right h₂⟩

theorem quotientBounds_spec (L A D : ℚ) {lo hi : ℚ} {b : ℝ} (hp : 0 < lo)
    (hl : (lo : ℝ) ≤ b) (hu : b ≤ hi) :
    ((quotientBounds L A D lo hi).1 : ℝ) ≤ clip L (D / max b A) ∧
    clip L (D / max b A) ≤ (quotientBounds L A D lo hi).2 := by
  have h : 0 < (lo : ℝ) := by exact_mod_cast hp
  have H := div_endpoints (D : ℝ) (lt_max_of_lt_left h : 0 < max (lo : ℝ) A)
    (max_le_max hl le_rfl) (max_le_max hu le_rfl)
  simp only [quotientBounds, clipped, clip, Rat.cast_min, Rat.cast_max, Rat.cast_neg,
    Rat.cast_div]
  exact ⟨max_le_max le_rfl (min_le_min le_rfl H.1),
    max_le_max le_rfl (min_le_min le_rfl H.2)⟩

/-- The lower loss is zero whenever the decoder interval contains t. -/
def squareBounds (t : ℚ) (g : ℚ × ℚ) : ℚ × ℚ :=
  ((max 0 (max (t-g.2) (g.1-t)))^2, (max (t-g.1) (g.2-t))^2)

theorem squareBounds_spec (t : ℚ) {g : ℚ × ℚ} {x : ℝ}
    (hl : (g.1 : ℝ) ≤ x) (hu : x ≤ g.2) :
    ((squareBounds t g).1 : ℝ) ≤ ((t : ℝ)-x)^2 ∧
    ((t : ℝ)-x)^2 ≤ (squareBounds t g).2 := by
  have H₁ : max 0 (max ((t : ℝ)-g.2) ((g.1 : ℝ)-t)) ≤ |(t : ℝ)-x| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (sub_le_sub_left hu _) (le_abs_self _)
    · exact le_trans (sub_le_sub_right hl _) (by rw [abs_sub_comm]; exact le_abs_self _)
  have H₂ : |(t : ℝ)-x| ≤ max ((t : ℝ)-g.1) ((g.2 : ℝ)-t) := by
    rw [abs_le]
    constructor
    · linarith [le_max_right ((t : ℝ)-g.1) ((g.2 : ℝ)-t)]
    · exact le_max_of_le_left (sub_le_sub_left hl _)
  simp only [squareBounds, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, Rat.cast_pow]
  rw [← sq_abs ((t : ℝ)-x)]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) H₁ 2,
    pow_le_pow_left₀ (abs_nonneg _) H₂ 2⟩

end Witsenhausen.Numeric
