module

public import Witsenhausen.DecoderBounds

@[expose] public section


namespace Witsenhausen.Numeric

private theorem max_width (A : ℚ) {a b : ℚ} (h : a ≤ b) :
    max b A - max a A ≤ b-a := by
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left a A]) (by linarith [le_max_right a A])

private theorem min_width (A : ℚ) {a b : ℚ} (h : a ≤ b) :
    min b A - min a A ≤ b-a := by
  rw [sub_le_comm]
  have : min b A - (b-a) ≤ min a A :=
    le_min (by linarith [min_le_left b A]) (by linarith [min_le_right b A])
  linarith

private theorem clipped_width (L : ℚ) {a b : ℚ} (h : a ≤ b) :
    clipped L b - clipped L a ≤ b-a := by
  unfold clipped
  rw [max_comm (-L) _, max_comm (-L) _, min_comm L _, min_comm L _]
  exact (max_width (-L) (min_le_min h le_rfl)).trans (min_width L h)

theorem quotient_width (L A D : ℚ) {lo hi : ℚ} (hp : 0 < lo) (h : lo ≤ hi) :
    let g := quotientBounds L A D lo hi
    g.2 - g.1 ≤ |D| / lo^2 * (hi-lo) := by
  let a := max lo A
  let b := max hi A
  have ha : lo ≤ a := le_max_left _ _
  have hab : a ≤ b := max_le_max h le_rfl
  have h₁ := hp.trans_le ha
  have h₂ := h₁.trans_le hab
  have hprod : lo^2 ≤ a*b := by
    rw [sq]
    exact mul_le_mul ha (ha.trans hab) hp.le h₁.le
  have h₃ : max (D/a) (D/b) - min (D/a) (D/b) = |D/a - D/b| := by
    rcases le_total (D/a) (D/b) with h' | h'
    · rw [max_eq_right h', min_eq_left h', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h')]
    · rw [max_eq_left h', min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
  have he : D/a - D/b = D * (b-a) / (a*b) := by field_simp
  refine (clipped_width L (min_le_max : min (D/a) (D/b) ≤ max (D/a) (D/b))).trans ?_
  rw [h₃, he, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_pos (mul_pos h₁ h₂), div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (max_width A h) (abs_nonneg D))
    (mul_pos h₁ h₂).le).trans (div_le_div_of_nonneg_left
      (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h)) (by positivity) hprod)

theorem square_width (t L : ℚ) {g : ℚ × ℚ} (hl : -L ≤ g.1) (hu : g.2 ≤ L)
    (h : g.1 ≤ g.2) :
    (squareBounds t g).2 - (squareBounds t g).1 ≤ 2 * (|t|+L) * (g.2-g.1) := by
  let a := max 0 (max (t-g.2) (g.1-t))
  let b := max (t-g.1) (g.2-t)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := by
    unfold b
    rcases le_total g.1 t with h' | h'
    · exact le_max_of_le_left (sub_nonneg.mpr h')
    · exact le_max_of_le_right (sub_nonneg.mpr (h'.trans h))
  have hab : a ≤ b := max_le hb (max_le_max (sub_le_sub_left h _) (sub_le_sub_right h _))
  have hm : b ≤ |t| + L :=
    max_le (by linarith [le_abs_self t]) (by linarith [neg_le_abs t])
  have hd : b-a ≤ g.2-g.1 := by
    have h₁ : t-g.2 ≤ a := le_max_of_le_right (le_max_left _ _)
    have h₂ : g.1-t ≤ a := le_max_of_le_right (le_max_right _ _)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  change b^2-a^2 ≤ _
  rw [sq_sub_sq]
  exact mul_le_mul (by linarith) hd (sub_nonneg.mpr hab) (by linarith)

theorem noise_width (t L A D : ℚ) {lo hi : ℚ} (hL : 0 ≤ L) (hp : 0 < lo) (h : lo ≤ hi) :
    let w := squareBounds t (quotientBounds L A D lo hi)
    w.2 - w.1 ≤ 2 * (|t|+L) * (|D| / lo^2) * (hi-lo) := by
  have hl : -L ≤ (quotientBounds L A D lo hi).1 := le_max_left _ _
  have hu : (quotientBounds L A D lo hi).2 ≤ L :=
    max_le (by linarith) (min_le_left _ _)
  have ho : (quotientBounds L A D lo hi).1 ≤ (quotientBounds L A D lo hi).2 :=
    max_le_max le_rfl (min_le_min le_rfl min_le_max)
  refine (square_width t L hl hu ho).trans ?_
  rw [mul_assoc (2*(|t|+L))]
  exact mul_le_mul_of_nonneg_left (quotient_width L A D hp h) (by positivity)

end Witsenhausen.Numeric

