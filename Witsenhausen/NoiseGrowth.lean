module

public import Witsenhausen.EntryTransfer
public import Witsenhausen.MeshGrowth
public import Witsenhausen.NormIdentity

@[expose] public section


namespace Witsenhausen.Numeric

theorem abs_mid_le (R : ℕ) {n : ℕ} (i : Fin n) : |mid R i| ≤ R := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs, mid_cast, Rat.cast_natCast]
  exact abs_le.mpr (cellMid_mem_Icc (Nat.cast_nonneg _) _ _)

private theorem precision_bound {x w D : ℚ} {d n : ℕ} (hn : 1 ≤ n)
    (hx : x ≤ n) (hw : 0 ≤ w) (hw' : w ≤ 2^n) (hD : |D| ≤ 2^n) (hd : d ≤ n) :
    let C := 2*w*(|D| / halfFloor x ^ 2)
    DyadicRounding.precision (min (halfFloor x) ((1 / 2^d) / (C+1))) ≤ 12*n := by
  let a := halfFloor x
  let C := 2*w*(|D| / a ^ 2)
  have ha : 0 < a := halfFloor_pos x
  have hc : 0 ≤ C := by unfold C; positivity
  have h₁ : a⁻¹ ≤ 2^(2*n+1) := by
    rw [show a = 1 / (2*3^⌈x⌉₊) by rfl, one_div, inv_inv, pow_succ, pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3)
      (Nat.ceil_le.mpr hx)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (by norm_num)
  have h₂ : C ≤ 2^(6*n+3) := by
    rw [show 6*n+3=1+n+(n+(2*n+1)*2) by omega, pow_add, pow_add, pow_add, pow_mul, pow_one]
    unfold C
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num))
      (mul_le_mul hD (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity) (by positivity))
      (by positivity) (by positivity)
  have h₃ : C+1 ≤ 2^(6*n+4) := by
    rw [show 6*n+4=6*n+3+1 by omega, pow_succ]
    linarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n:=6*n+3)]
  apply (DyadicRounding.precision_spec (by positivity)).2
  apply lt_min
  · change (1:ℚ) / 2^(12*n) < a
    rw [one_div, ← inv_inv a]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (h₁.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega)))
  · rw [div_div, one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℚ) ≤ 2^d)
    rw [← pow_add] at h₄
    exact h₄.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))

private theorem mass_aux {R d n : ℕ} (hn : 1 ≤ n) (hr : R^2 ≤ n) (hd : d ≤ n)
    {N : ℕ} (i : Fin N) :
    massDegree (mid R i - R/(N:ℚ)) (mid R i + R/(N:ℚ)) d ≤ 12*n := by
  have hN : 1 ≤ (N:ℚ) := by exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have he : |(R:ℚ)/N| ≤ R := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hN
  have hm := abs_mid_le R i
  have aux (a : ℚ) (h : |a| ≤ R+R) : ⌈3*a^2⌉₊ ≤ 12*n := by
    rw [Nat.ceil_le]
    push_cast
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    have hr' : (R:ℚ)^2 ≤ n := by exact_mod_cast hr
    nlinarith
  exact max_le (aux _ ((abs_sub _ _).trans (add_le_add hm he)))
    (max_le (aux _ ((abs_add_le _ _).trans (add_le_add hm he))) (by omega))


private theorem noise_aux {T R B H d n m l : ℕ} (hn : 1 ≤ n) (hR : 2 ≤ R)
    (hw : 3*T+2*R+B+1 ≤ n) (hh : H*(1+(T+R)) ≤ n)
    (hm : 64*(T+R+1)^2 ≤ m) (hK : normExponent (T+R) ≤ n)
    (hd : d ≤ n) {t v : ℚ} (ht : |t| ≤ T) (hv : |v| ≤ R) (r : RectIdx m l) :
    noiseDegree B H r t v d ≤ 12*n := by
  have hy : |t+v| ≤ ((T+R:ℕ):ℚ) := by
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ht hv)
  have hx : (H:ℚ)*(1+|t+v|) ≤ n := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (Nat.cast_nonneg H)).trans ?_
    exact_mod_cast hh
  have hw' : |t|+(2*|t+v|+B) ≤ (2:ℚ)^n := by
    have h₁ : (3:ℚ)*T+2*R+B+1 ≤ n := by exact_mod_cast hw
    have h₂ : (n:ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    rw [Nat.cast_add] at hy
    linarith
  have hD : |derivPoly r (t+v)| ≤ (2:ℚ)^n := by
    apply le_trans _ ((norm_growth (T+R) m hm).trans (pow_le_pow_right₀ (by norm_num) hK))
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, derivPoly_cast, normBound_cast]
    apply abs_A_c_deriv_le_K_bound _ _ (repCode_mem_codeCube _ _ _)
    · rw [← Rat.cast_abs]
      exact_mod_cast hy
    · exact_mod_cast (show 1 ≤ T+R by omega)
    · exact_mod_cast hm
  refine max_le ?_ (precision_bound hn hx (by positivity) hw' hD hd)
  rw [Nat.ceil_le]
  push_cast
  linarith [Nat.cast_nonneg (α := ℚ) n]


/-- Uniform bounds for both adaptive Taylor orders over every rectangle,
action, and Gaussian cell visited by the executable solver. -/
theorem adaptive_degrees_linear (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p : ℕ, let z := params k σ p
      ∀ i : Fin z.cells,
        massDegree (mid z.R i - z.R/(z.cells:ℚ)) (mid z.R i + z.R/(z.cells:ℚ)) z.d ≤ C*(p+1) ∧
        ∀ j : Fin z.actions, ∀ r : RectIdx z.m z.l,
          noiseDegree z.B z.H r (mid z.T j) (mid z.R i) z.d ≤ C*(p+1) := by
  obtain ⟨E,hE⟩ := mesh_growth k σ hk hs
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  let c := growthConstant k σ B H + E + 1
  refine ⟨12*c, fun p i => ?_⟩
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  let S := T+R
  let W := 3*T+2*R+B+1
  let n := c*(p+1)
  have hn : 1 ≤ n := by unfold n c; exact Nat.mul_pos (by omega) (by omega)
  have hd : (params k σ p).d ≤ n :=
    (hE p).2.2.trans (Nat.mul_le_mul_right (p+1) (by unfold c; omega : E ≤ c))
  have hg : indexBudget H S W p ≤ n :=
    (budget_growth k σ hk hs B H p).trans
      (Nat.mul_le_mul_right (p+1) (by unfold c; omega : growthConstant k σ B H ≤ c))
  unfold indexBudget factorExponent ampExponent at hg
  have hh : H*(1+S) ≤ n := by rw [mul_assoc 2 H (1+S)] at hg; omega
  have hw : W ≤ n := by omega
  have hK : normExponent S ≤ n := by omega
  have hr : R^2 ≤ n := by
    have hr' : R^2 ≤ (S+1)^2 := Nat.pow_le_pow_left (by unfold S; omega) 2
    omega
  rw [mul_assoc 12 c]
  refine ⟨mass_aux hn hr hd i, fun j r => ?_⟩
  exact noise_aux hn (radius_spec k σ hk hs B p).1 hw hh (order_spec H S W p).1 hK hd
    (abs_mid_le T j) (abs_mid_le R i) r

end Witsenhausen.Numeric

