module

public import Witsenhausen.GaussianCells
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


namespace Witsenhausen.Numeric

theorem expTaylor_gap (x : ℝ) (q : ℕ) (hx : 0 ≤ x) (h : 6*x ≤ ↑(2*q+1 : ℕ)) :
    seriesE x (2*q) - seriesE x (2*q+1) ≤ 1 / 2^(2*q+1) := by
  have e : seriesE x (2*q+1) = seriesE x (2*q) + (-x)^(2*q+1) / (2*q+1).factorial := rfl
  rw [e, Odd.neg_pow (show Odd (2*q+1) from ⟨q,rfl⟩), neg_div, sub_add_cancel_left, neg_neg]
  let n := 2*q+1
  have h₁ : (n:ℝ)^n / n.factorial ≤ 3^n := by
    apply (Real.pow_div_factorial_le_exp n (by positivity : (0:ℝ) ≤ n) n).trans
    rw [← mul_one (n:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  have h₂ : (6*x)^n / n.factorial ≤ 3^n :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n) (by positivity)).trans h₁
  rw [show 6*x = 3*(2*x) by ring, mul_pow, mul_pow, mul_div_assoc] at h₂
  have h₃ := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^n)).mp
    (show (3:ℝ)^n * (2^n*x^n/n.factorial) ≤ 3^n*1 from by simpa using h₂)
  rw [le_div_iff₀ (by positivity), mul_comm, ← mul_div_assoc]
  exact h₃

theorem expNegBounds_width (x : ℚ) (q : ℕ) (hx : 0 ≤ x) (h : 6*x ≤ ↑(2*q+1 : ℕ)) :
    (expNegBounds x q).2 - (expNegBounds x q).1 ≤ 1 / 2^(2*q+1) := by
  unfold expNegBounds
  apply le_trans (sub_le_sub_left (le_max_right (0:ℚ) _) _)
  have castE (n : ℕ) : ((seriesE x n : ℚ) : ℝ) = seriesE (x:ℝ) n := by
    induction n <;> simp_all [seriesE]
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, castE]
  exact expTaylor_gap x q (by exact_mod_cast hx) (by exact_mod_cast h)

private theorem atan_gap (x : ℝ) (q : ℕ) (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    seriesA x (2*q) - seriesA x (2*q+1) ≤ 1 / 2^q := by
  unfold seriesA
  rw [Finset.sum_range_succ _ (2*q+1), sub_add_cancel_left,
    Odd.neg_pow (show Odd (2*q+1) from ⟨q,rfl⟩), one_pow, neg_one_mul, neg_div, neg_neg]
  let n := 2*(2*q+1)+1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  apply (div_le_self (by positivity) hn).trans
  rw [← one_pow q (M := ℝ), ← div_pow]
  exact (pow_le_pow_left₀ hx hh n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show q ≤ n by unfold n; omega))

private theorem pi_gap (q : ℕ) :
    ((piBounds q).2 : ℝ) - ((piBounds q).1 : ℝ) ≤ 20 / 2^q := by
  have castA (x : ℚ) (n : ℕ) : ((seriesA x n : ℚ) : ℝ) = seriesA (x:ℝ) n := by
    simp [seriesA]
  simp only [piBounds, Rat.cast_sub, Rat.cast_mul, castA]
  push_cast
  have a := atan_gap (5:ℝ)⁻¹ q (by positivity) (by norm_num)
  have b := atan_gap (239:ℝ)⁻¹ q (by positivity) (by norm_num)
  rw [show (20:ℝ)/2^q = 20*(1/2^q) by ring]
  linarith

theorem normalizer_width (q : ℕ) :
    ((normalizer q).2 : ℝ) - ((normalizer q).1 : ℝ) ≤ 42 / 2^q := by
  let U := (sqrtFloor (2*(piBounds q).2) q : ℝ)
  let L := ((normalizer q).1 : ℝ)
  let e : ℝ := 1 / 2^q
  have he : 0 ≤ e := by unfold e; positivity
  have hL : 1 ≤ L := (normalizer_spec q).1
  have hU : 0 ≤ U := by unfold U sqrtFloor; positivity
  have ls : ((sqrtFloor (2*(piBounds q).1) q) : ℝ) ≤ L := by
    unfold L normalizer
    simp only [Rat.cast_max]
    exact le_max_right _ _
  have hhi : U^2 ≤ 2 * ((piBounds q).2 : ℝ) := by
    have a := (floor_bounds (2*(piBounds q).2) q).1
    rw [Rat.cast_mul, Rat.cast_ofNat, max_eq_right (by linarith [(piBounds_spec q).2, Real.two_le_pi])] at a
    exact a
  have hlo : 2*((piBounds q).1 : ℝ) ≤ (L+e)^2 := by
    have b := (floor_bounds (2*(piBounds q).1) q).2
    rw [Rat.cast_mul, Rat.cast_ofNat] at b
    exact b.trans (pow_le_pow_left₀ (by unfold sqrtFloor; positivity) (add_le_add_left ls _) 2)
  have hsq : U^2 - (L+e)^2 ≤ 40*e := by
    have h := pi_gap q
    rw [show (20:ℝ)/2^q = 20*e by unfold e; ring] at h
    linarith
  have hfinal : U - (L+e) ≤ 40*e := by
    by_cases h : U ≤ L+e
    · linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (show 0 ≤ U+(L+e)-1 by linarith)]
  have u : ((normalizer q).2 : ℝ) = U+e := by
    simp [normalizer,U,e]
  rw [u, show (42:ℝ)/2^q = 42*e by unfold e; ring]
  change U+e-L ≤ 42*e
  linarith

private theorem moment_gap (a b : ℝ) (q : ℕ) (ab : a ≤ b)
    (ha : 3*a^2 ≤ ↑(2*q+1 : ℕ)) (hb : 3*b^2 ≤ ↑(2*q+1 : ℕ)) :
    (primitiveE b (2*q) - primitiveE a (2*q)) -
      (primitiveE b (2*q+1) - primitiveE a (2*q+1)) ≤ (b-a)*(1 / 2^(2*q+1)) := by
  let e : ℝ := 1 / 2^(2*q+1)
  let F (x : ℝ) := x*e - (primitiveE x (2*q) - primitiveE x (2*q+1))
  let G (x : ℝ) := e - (seriesE (x^2/2) (2*q) - seriesE (x^2/2) (2*q+1))
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    unfold G
    rw [← one_mul e]
    exact (((hasDerivAt_id' x).mul_const e).sub
      ((derivPrimitive (2*q) x).sub (derivPrimitive (2*q+1) x)))
  have hm : MonotoneOn F (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    obtain ⟨ax,xb⟩ := Set.mem_Icc.mp (interior_subset hx)
    apply sub_nonneg.mpr
    apply expTaylor_gap _ _ (by positivity)
    by_cases h : 0 ≤ x
    · nlinarith
    · nlinarith
  have he := hm (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  unfold F e at he
  linarith

private theorem quotient_gap (lo hi d D : ℝ) (hd : 1 ≤ d) (hdD : d ≤ D)
    (h : max 0 (lo/D) ≤ min 1 (hi/d)) :
    min 1 (hi/d) - max 0 (lo/D) ≤ hi-lo+(D-d) := by
  let u := min 1 (hi/d)
  let l := max 0 (lo/D)
  have hu : u*d ≤ hi := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hl : lo ≤ l*D := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
  have hl1 : l ≤ 1 := h.trans (min_le_left _ _)
  have hlu : l ≤ u := h
  change u-l ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hdD)]

theorem massBounds_width (a b : ℚ) (q : ℕ) (ab : a ≤ b)
    (ha : 3*a^2 ≤ ↑(2*q+1 : ℕ)) (hb : 3*b^2 ≤ ↑(2*q+1 : ℕ)) :
    (massBounds a b q).2 - (massBounds a b q).1 ≤
      (b-a)*(1 / 2^(2*q+1)) + 42 / 2^q := by
  have castP (z : ℚ) (n : ℕ) : ((primitiveE z n : ℚ):ℝ) = primitiveE (z:ℝ) n := by
    simp [primitiveE]
  have h := massBounds_spec a b ab q
  have hle := h.1.trans h.2
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [massBounds, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_one,
    Rat.cast_zero, Rat.cast_sub, castP, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_add, Rat.cast_ofNat] at hle ⊢
  obtain ⟨hd,h₁,h₂⟩ := normalizer_spec q
  apply (quotient_gap _ _ _ _ hd (h₁.trans h₂) hle).trans
  exact add_le_add (moment_gap a b q (by exact_mod_cast ab) (by exact_mod_cast ha)
    (by exact_mod_cast hb)) (normalizer_width q)




theorem massBounds_precise (a b : ℚ) (q d : ℕ) (ab : a ≤ b)
    (ha : 3*a^2 ≤ ↑(2*q+1 : ℕ)) (hb : 3*b^2 ≤ ↑(2*q+1 : ℕ)) (hd : d+6 ≤ q) :
    (massBounds a b q).2 - (massBounds a b q).1 < 1 / 2^d := by
  apply (massBounds_width a b q ab ha hb).trans_lt
  push_cast at ha hb
  have hq : (q:ℚ)+1 ≤ 2^q := by exact_mod_cast Nat.lt_two_pow_self (n := q)
  have hba : b-a ≤ 2 * 2^q := by
    nlinarith [sq_nonneg (a+1), sq_nonneg (b-1)]
  have h₁ : (b-a)*(1 / 2^(2*q+1)) ≤ (1:ℚ) / 2^q := by
    rw [pow_succ, pow_mul', sq]
    field_simp
    linarith
  have h₂ : (43:ℚ) / 2^q < 1 / 2^d := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
    rw [pow_add] at hle
    linarith [show (0:ℚ) < 2^d by positivity]
  apply lt_of_le_of_lt _ h₂
  exact (add_le_add_left h₁ _).trans (by rw [← add_div]; norm_num)

end Witsenhausen.Numeric
