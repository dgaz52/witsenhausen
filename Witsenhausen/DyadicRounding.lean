module

public import Witsenhausen.GridTable

@[expose] public section


namespace Witsenhausen.DyadicRounding

/-- Round a rational lower endpoint down to a dyadic, then clip at zero. -/
def lower (d : ℕ) (a : ℚ) : ℚ :=
  max 0 ((⌊a * 2^d⌋ : ℤ) / (2^d : ℚ))

theorem lower_spec {x : ℝ} {a b : ℚ} {d : ℕ} (hx : 0 ≤ x)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (hw : (b : ℝ) - a < 1 / 2^d) :
    0 ≤ (lower d a : ℝ) ∧ (lower d a : ℝ) ≤ x ∧
      x - (lower d a : ℝ) < 2 / 2^d := by
  have hl : (⌊a * 2^d⌋ : ℤ) / (2^d : ℚ) ≤ a :=
    (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  have hu : a < (⌊a * 2^d⌋ : ℤ) / (2^d : ℚ) + 1 / 2^d := by
    rw [← add_div, lt_div_iff₀ (by positivity)]
    exact Int.lt_floor_add_one _
  have h₁ : 0 ≤ lower d a := le_max_left _ _
  have h₂ : (lower d a : ℝ) ≤ x := by
    unfold lower
    rw [Rat.cast_max]
    exact max_le (by simpa using hx) ((Rat.cast_le.mpr hl).trans ha)
  have h₃ : a < lower d a + 1 / 2^d :=
    hu.trans_le (add_le_add_left (le_max_right _ _) _)
  have h₄ : (a : ℝ) < (lower d a : ℝ) + 1 / 2^d := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      using (Rat.cast_lt (K := ℝ)).mpr h₃
  refine ⟨by exact_mod_cast h₁, h₂, ?_⟩
  rw [show (2:ℝ) / 2^d = 1 / 2^d + 1 / 2^d by ring]
  linarith

theorem mass_deficit {n d : ℕ} {η P : ℝ} (hn : 0 < n) (hP : 0 ≤ P)
    (hd : (1:ℝ) / 2^d < η / (128 * n * (P + 1)))
    (x : Fin n → ℝ) (a b : Fin n → ℚ)
    (h : ∀ i, 0 ≤ x i ∧ (a i : ℝ) ≤ x i ∧ x i ≤ b i ∧
      (b i : ℝ) - a i < 1 / 2^d) :
    (∑ i, (x i - (lower d (a i) : ℝ))) < η / (8 * (P + 1)) := by
  have h₁ : (∑ i, (x i - (lower d (a i) : ℝ))) < ∑ _i : Fin n, (2:ℝ)/2^d := by
    apply Finset.sum_lt_sum_of_nonempty ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    intro i _
    obtain ⟨hx,ha,hb,hw⟩ := h i
    exact (lower_spec hx ha hb hw).2.2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  apply h₁.trans
  rw [lt_div_iff₀ (by positivity)] at hd ⊢
  apply lt_of_le_of_lt _ hd
  rw [show (2:ℝ)/2^d = 2 * (1/2^d) by ring]
  have : 0 ≤ (1:ℝ)/2^d * n * (P+1) := by positivity
  linarith


/-- The least bit precision with reciprocal power of two strictly below the tolerance. -/
def precision (tol : ℚ) : ℕ :=
  let n := ⌊1 / tol⌋₊
  if n = 0 then 0 else n.log2 + 1

theorem precision_spec {tol : ℚ} (ht : 0 < tol) :
    (1:ℚ)/2^(precision tol) < tol ∧
    ∀ d : ℕ, (1:ℚ)/2^d < tol → precision tol ≤ d := by
  have iff' (d : ℕ) : (1:ℚ)/2^d < tol ↔ ⌊1/tol⌋₊ < 2^d := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity), div_lt_iff₀ ht,
      Nat.cast_pow, Nat.cast_ofNat, mul_comm tol]
  unfold precision
  dsimp only
  split
  · rename_i he
    exact ⟨(iff' 0).mpr (by rw [he]; decide), fun d _ => Nat.zero_le d⟩
  · rename_i he
    refine ⟨(iff' _).mpr Nat.lt_log2_self, ?_⟩
    intro d hd
    apply Nat.succ_le_of_lt
    by_contra! h
    exact (not_le.mpr ((iff' d).mp hd)) ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.log2_self_le he))


/-- Joint precision for an axis of n cells with a rational loss bound P. -/
def bits (η P : ℚ) (n : ℕ) : ℕ := precision (η / (128 * n * (P + 1)))

theorem bits_spec {n : ℕ} {η P : ℚ} (hn : 0 < n) (hP : 0 ≤ P) (hη : 0 < η) :
    (1:ℝ) / 2^(bits η P n) < (η:ℝ) / (128 * n * ((P:ℝ) + 1)) := by
  have h := (precision_spec (tol := η / (128 * n * (P + 1))) (by positivity)).1
  simpa only [bits, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_add] using (Rat.cast_lt (K := ℝ)).mpr h

theorem entry_error {n d : ℕ} {η P x : ℝ} {a b : ℚ}
    (hn : 0 < n) (hP : 0 ≤ P)
    (hd : (1:ℝ) / 2^d < η / (128 * n * (P + 1)))
    (hx : 0 ≤ x) (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (hw : (b : ℝ) - a < 1 / 2^d) :
    |(lower d a : ℝ) - x| < η / 8 := by
  obtain ⟨_,hle,hlt⟩ := lower_spec hx ha hb hw
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  apply hlt.trans
  rw [lt_div_iff₀ (by positivity)] at hd ⊢
  apply lt_of_le_of_lt _ hd
  rw [show (2:ℝ)/2^d = 2 * (1/2^d) by ring]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ n * (P+1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1/2^d by positivity),
    show (0:ℝ) ≤ 1/2^d by positivity]

end Witsenhausen.DyadicRounding
