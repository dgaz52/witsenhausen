module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.PosteriorGaussian
public import Witsenhausen.Compactness
public import Witsenhausen.OptimalExistence
public import Witsenhausen.FiniteTables

@[expose] public section


/-!
# Witsenhausen's Counterexample — Section 2.3: Concrete Cutoffs, Dyadic Code Rectangles,
# Truncation Error, and Rectangle Replacement Error

This file formalizes Chapter 2, Section 2.3 of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Standard parameter choices** for `k > 0, σ > 0`:
   - `BParam`, `HParam`, `DParam`
   - `BParam_ge`, `HParam_ge`
2. **Explicit stage parameters** (`stageR`, `stageT`, `stageS`, `stageW`, `stageM`, `stageL`,
   `stageK`, `stageB0`, `stageC`) with proved strict error inequalities against `stageEta p`:
   - `(3kσ² + 2D + 54T² + 6B² + 36) exp(-R²/4) < η`
   - `2 W C (2(m + 2) 2^(-m) + K 2^(1 - l)) < η`
3. **Dyadic code rectangles** `RectIdx m l`, midpoint representative `repCode`, and `inRect`:
   - `repCode_mem_codeCube`, `inRect_repCode`, `exists_inRect`
4. **Truncation error `< η`**:
   - `R_trunc`, `Q_trunc`, `m_trunc`, `M_trunc`
   - `R_c_sub_R_trunc_le`
   - `M_val_sub_M_trunc_lt_eta`
   - `witsCost_sub_trunc_lt_eta`
5. **Rectangle replacement error `< η`**:
   - `abs_A_c_le_K_bound`, `abs_A_c_deriv_le_K_bound`
   - `abs_A_c_sub_le_of_inRect`, `abs_A_c_deriv_sub_le_of_inRect`
   - `abs_g_c_sub_lt_of_inRect`
   - `abs_R_trunc_sub_lt_of_inRect`
   - `abs_M_trunc_sub_lt_of_inRect`
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Standard parameter choices (Sections 2.2 & 2.3) -/

/-- Standard decoder clip offset `B = ⌈2 + 2 σ⌉`. -/
noncomputable def BParam (σ : ℝ) : ℕ :=
  Nat.ceil (2 + 2 * σ)

/-- Standard denominator floor exponent `H = ⌈2 + 2 σ + 2 σ²⌉`. -/
noncomputable def HParam (σ : ℝ) : ℕ :=
  Nat.ceil (2 + 2 * σ + 2 * σ ^ 2)

/-- Standard zero-action risk upper bound `D = 8 + 2 B²`. -/
noncomputable def DParam (σ : ℝ) : ℝ :=
  8 + 2 * (BParam σ : ℝ) ^ 2

lemma BParam_ge (σ : ℝ) : 2 + 2 * σ ≤ (BParam σ : ℝ) :=
  Nat.le_ceil _

lemma HParam_ge (σ : ℝ) : 2 + 2 * σ + 2 * σ ^ 2 ≤ (HParam σ : ℝ) :=
  Nat.le_ceil _

lemma BParam_nonneg (σ : ℝ) : (0 : ℝ) ≤ (BParam σ : ℝ) :=
  Nat.cast_nonneg _

lemma HParam_nonneg (σ : ℝ) : (0 : ℝ) ≤ (HParam σ : ℝ) :=
  Nat.cast_nonneg _

lemma DParam_pos (σ : ℝ) : 0 < DParam σ := by
  unfold DParam
  positivity

/-! ### Section 2: Explicit stage parameters (Section 2.3) -/

/-- Auxiliary lemma: `exp (-R² / 4) ≤ 32 / R⁴` for `R > 0`. -/
lemma exp_neg_sq_div_four_le {R : ℝ} (hR : 0 < R) :
    Real.exp (-R ^ 2 / 4) ≤ 32 / R ^ 4 := by
  have h1 : (R ^ 2 / 4) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (R ^ 2 / 4) :=
    Real.pow_div_factorial_le_exp (R ^ 2 / 4) (by positivity) 2
  have h2 : R ^ 4 / 32 ≤ Real.exp (R ^ 2 / 4) := by
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac] at h1
    linarith
  have hR4 : 0 < R ^ 4 := by positivity
  have hexp : 0 < Real.exp (R ^ 2 / 4) := Real.exp_pos _
  rw [show -R ^ 2 / 4 = -(R ^ 2 / 4) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ hexp hR4]
  linarith

/-- Existence of cutoffs `R ≥ 2` and `T > 2 σ R + √(D / k) + 1` satisfying the
Section 2.3 Gaussian truncation error bound `< η`. -/
theorem exists_stageR_T {k σ η : ℝ} (hk : 0 < k) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ R : ℕ, 2 ≤ R ∧
      let T : ℕ := Nat.floor (2 * σ * (R : ℝ) + Real.sqrt (DParam σ / k) + 1) + 1
      2 * σ * (R : ℝ) + Real.sqrt (DParam σ / k) + 1 < (T : ℝ) ∧
      (3 * k * σ ^ 2 + 2 * DParam σ + 54 * (T : ℝ) ^ 2 + 6 * (BParam σ : ℝ) ^ 2 + 36) *
        Real.exp (-((R : ℝ) ^ 2) / 4) < η := by
  set C₀ : ℝ := Real.sqrt (DParam σ / k) + 2
  have hC₀ : 0 ≤ C₀ := by positivity
  set A : ℝ := 432 * σ ^ 2
  set B₀ : ℝ := 3 * k * σ ^ 2 + 2 * DParam σ + 108 * C₀ ^ 2 + 6 * (BParam σ : ℝ) ^ 2 + 36
  have hA : 0 ≤ A := by positivity
  have hB₀ : 0 < B₀ := by
    have hD := DParam_pos σ
    positivity
  set R : ℕ := max 2 (Nat.ceil (Real.sqrt (32 * (A + B₀) / η)) + 1)
  refine ⟨R, le_max_left _ _, ?_, ?_⟩
  · exact_mod_cast Nat.lt_floor_add_one _
  · set T : ℕ := Nat.floor (2 * σ * (R : ℝ) + Real.sqrt (DParam σ / k) + 1) + 1
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_left 2 _
    have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
    have hR_sq_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
    have hT_le : (T : ℝ) ≤ 2 * σ * (R : ℝ) + C₀ := by
      have hfl : (Nat.floor (2 * σ * (R : ℝ) + Real.sqrt (DParam σ / k) + 1) : ℝ) ≤
          2 * σ * (R : ℝ) + Real.sqrt (DParam σ / k) + 1 :=
        Nat.floor_le (by positivity)
      have hcast : (T : ℝ) = (Nat.floor (2 * σ * (R : ℝ) + Real.sqrt (DParam σ / k) + 1) : ℝ) + 1 := by
        simp [T]
      linarith
    have hT_sq : (T : ℝ) ^ 2 ≤ 8 * σ ^ 2 * (R : ℝ) ^ 2 + 2 * C₀ ^ 2 := by
      have h1 : (T : ℝ) ^ 2 ≤ (2 * σ * (R : ℝ) + C₀) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2
      nlinarith [sq_nonneg (2 * σ * (R : ℝ) - C₀)]
    have hpref_le :
        3 * k * σ ^ 2 + 2 * DParam σ + 54 * (T : ℝ) ^ 2 + 6 * (BParam σ : ℝ) ^ 2 + 36 ≤
          A * (R : ℝ) ^ 2 + B₀ := by
      dsimp only [A, B₀]
      linarith
    have hpref_le2 : A * (R : ℝ) ^ 2 + B₀ ≤ (A + B₀) * (R : ℝ) ^ 2 := by
      nlinarith
    have hexp_le : Real.exp (-((R : ℝ) ^ 2) / 4) ≤ 32 / (R : ℝ) ^ 4 :=
      exp_neg_sq_div_four_le hR_pos
    have hprod_le :
        (3 * k * σ ^ 2 + 2 * DParam σ + 54 * (T : ℝ) ^ 2 + 6 * (BParam σ : ℝ) ^ 2 + 36) *
          Real.exp (-((R : ℝ) ^ 2) / 4) ≤ 32 * (A + B₀) / (R : ℝ) ^ 2 := by
      calc (3 * k * σ ^ 2 + 2 * DParam σ + 54 * (T : ℝ) ^ 2 + 6 * (BParam σ : ℝ) ^ 2 + 36) *
              Real.exp (-((R : ℝ) ^ 2) / 4)
          ≤ ((A + B₀) * (R : ℝ) ^ 2) * (32 / (R : ℝ) ^ 4) :=
            mul_le_mul (le_trans hpref_le hpref_le2) hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = 32 * (A + B₀) / (R : ℝ) ^ 2 := by
            have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
            field_simp [hRne]
    have hR_gt : Real.sqrt (32 * (A + B₀) / η) < (R : ℝ) := by
      have h1 : Real.sqrt (32 * (A + B₀) / η) ≤ (Nat.ceil (Real.sqrt (32 * (A + B₀) / η)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.sqrt (32 * (A + B₀) / η)) + 1 : ℕ) ≤ R := le_max_right _ _
      have h2' : (Nat.ceil (Real.sqrt (32 * (A + B₀) / η)) : ℝ) + 1 ≤ (R : ℝ) := by
        exact_mod_cast h2
      linarith
    have hR2_gt : 32 * (A + B₀) / η < (R : ℝ) ^ 2 := by
      have hsq_nn : 0 ≤ 32 * (A + B₀) / η := by positivity
      have h1 : (Real.sqrt (32 * (A + B₀) / η)) ^ 2 < (R : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hR_gt (Real.sqrt_nonneg _) (by norm_num)
      rwa [Real.sq_sqrt hsq_nn] at h1
    have hlt_eta : 32 * (A + B₀) / (R : ℝ) ^ 2 < η := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      have hmul := (div_lt_iff₀ hη).mp hR2_gt
      linarith
    exact lt_of_le_of_lt hprod_le hlt_eta

/-- Stage truncation radius `R ≥ 2` at `(k, σ, p)`. -/
noncomputable def stageR (k σ : ℝ) (p : ℕ) : ℕ :=
  if h : 0 < k ∧ 0 < σ then
    Classical.choose (exists_stageR_T h.1 h.2 (stageEta_pos p))
  else 2

/-- Stage action cutoff `T` at `(k, σ, p)`. -/
noncomputable def stageT (k σ : ℝ) (p : ℕ) : ℕ :=
  Nat.floor (2 * σ * (stageR k σ p : ℝ) + Real.sqrt (DParam σ / k) + 1) + 1

/-- Stage observation cutoff `S = T + R` at `(k, σ, p)`. -/
noncomputable def stageS (k σ : ℝ) (p : ℕ) : ℕ :=
  stageT k σ p + stageR k σ p

/-- Stage residual bound `W = 3 T + 2 R + B + 1` at `(k, σ, p)`. -/
noncomputable def stageW (k σ : ℝ) (p : ℕ) : ℕ :=
  3 * stageT k σ p + 2 * stageR k σ p + BParam σ + 1

lemma stageR_ge_two (k σ : ℝ) (p : ℕ) : 2 ≤ stageR k σ p := by
  unfold stageR
  split_ifs with h
  · exact (Classical.choose_spec (exists_stageR_T h.1 h.2 (stageEta_pos p))).1
  · exact le_rfl

lemma stageT_gt {k σ : ℝ} (_hk : 0 < k) (_hσ : 0 < σ) (p : ℕ) :
    2 * σ * (stageR k σ p : ℝ) + Real.sqrt (DParam σ / k) + 1 < (stageT k σ p : ℝ) := by
  unfold stageT
  exact_mod_cast Nat.lt_floor_add_one _

lemma stageS_ge_one (k σ : ℝ) (p : ℕ) : 1 ≤ stageS k σ p := by
  have hR := stageR_ge_two k σ p
  unfold stageS
  omega

lemma stageW_pos (k σ : ℝ) (p : ℕ) : 0 < stageW k σ p := by
  unfold stageW
  omega

lemma stageR_T_tail_lt_eta {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) :
    (3 * k * σ ^ 2 + 2 * DParam σ + 54 * (stageT k σ p : ℝ) ^ 2 +
      6 * (BParam σ : ℝ) ^ 2 + 36) * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) < stageEta p := by
  have hspec := (Classical.choose_spec (exists_stageR_T hk hσ (stageEta_pos p))).2.2
  have hR : stageR k σ p = Classical.choose (exists_stageR_T hk hσ (stageEta_pos p)) := by
    simp [stageR, hk, hσ]
  simpa only [stageT, hR] using hspec

/-- Elementary inequality `(n + 1)² ≤ 16 * (3 / 2)^n` for all `n : ℕ`. -/
lemma succ_sq_le_mul_three_halves_pow (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> norm_num
    · have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      have hstep : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc ((k + 1 + 1 : ℕ) : ℝ) ^ 2
          ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 16 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Elementary inequality `(n + 2)² ≤ 9 * 2^n` for all `n : ℕ`. -/
lemma add_two_sq_le_nine_mul_two_pow (n : ℕ) :
    ((n : ℝ) + 2) ^ 2 ≤ 9 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hstep : ((k + 1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) + 3 := by push_cast; linarith
      have hsq : (((k + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ 2 * ((k : ℝ) + 2) ^ 2 := by
        push_cast
        nlinarith
      calc (((k + 1 : ℕ) : ℝ) + 2) ^ 2
          ≤ 2 * ((k : ℝ) + 2) ^ 2 := hsq
        _ ≤ 2 * (9 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 9 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Summability of `n ↦ (n + 1)² * (1 / 2)^n`. -/
lemma summable_sq_mul_half_pow :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by
  have hgeom : Summable (fun n : ℕ => 16 * (3 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  calc ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n
      ≤ (16 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (succ_sq_le_mul_three_halves_pow n) (by positivity)
    _ = 16 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = 16 * (3 / 4 : ℝ) ^ n := by norm_num

/-- Summability of the shifted tail series in `K_bound`. -/
lemma summable_K_bound_tail (m : ℕ) :
    Summable (fun j : ℕ => ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1)) := by
  have h := (summable_nat_add_iff (m + 1)).mpr summable_sq_mul_half_pow
  refine h.congr (fun j => ?_)
  have h1 : j + (m + 1) + 1 = j + m + 2 := by omega
  have h2 : j + (m + 1) = j + m + 1 := by omega
  rw [h1, h2]

/-- Section 2.3 uniform norm bound `K(S, m)` for `A_c`, `A_c'`, `A_c''` on `[-S, S]`. -/
noncomputable def K_bound (S : ℝ) (m : ℕ) : ℝ :=
  1 + (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) +
    ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1)

lemma one_le_K_bound {S : ℝ} (hS : 0 ≤ S) (m : ℕ) : 1 ≤ K_bound S m := by
  unfold K_bound
  have h1 : 0 ≤ ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg
      (mul_nonneg (sq_nonneg _) (le_of_lt (weightD_pos j))) (pow_nonneg hS j))
  have h2 : 0 ≤ ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1) :=
    tsum_nonneg (fun _ => by positivity)
  linarith

/-- Uniform upper bound on `K_bound S m` for all `m ≥ m₀ ≥ 64(S + 1)²`. -/
lemma K_bound_le_of_ge {S : ℝ} (hS : 0 ≤ S) {m₀ m : ℕ}
    (hm₀ : 64 * (S + 1) ^ 2 ≤ (m₀ : ℝ)) (hm : m₀ ≤ m) :
    K_bound S m ≤
      1 + (∑ j ∈ Finset.range (m₀ + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) +
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n := by
  unfold K_bound
  -- Split the finite sum at m₀ + 1
  have hsplit :
      ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j =
        (∑ j ∈ Finset.range (m₀ + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) +
        (∑ j ∈ Finset.Ico (m₀ + 1) (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m₀ + 1 ≤ m + 1)]
  rw [hsplit]
  have hmid :
      ∑ j ∈ Finset.Ico (m₀ + 1) (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j ≤
        ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
    calc ∑ j ∈ Finset.Ico (m₀ + 1) (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j
        ≤ ∑ j ∈ Finset.Ico (m₀ + 1) (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hgt : m₀ < j := (Finset.mem_Ico.mp hj).1
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (weightD_mul_pow_le hS hm₀ hgt) (sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hfull :
      (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) +
        (∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1)) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n := by
    have h := summable_sq_mul_half_pow.sum_add_tsum_nat_add (m + 1)
    convert h using 2
  linarith

/-- Existence of `m ≥ 64(S + 1)²` and `l ≥ 1` satisfying the Section 2.3 rectangle
replacement error inequality `< η`. -/
theorem exists_stageM_L {S W H η : ℝ} (hS : 0 ≤ S) (hW : 0 < W) (hη : 0 < η) :
    ∃ m : ℕ, ∃ l : ℕ,
      64 * (S + 1) ^ 2 ≤ (m : ℝ) ∧ 1 ≤ l ∧
      let b0 := denomFloor H S
      let K := K_bound S m
      let C_div := b0⁻¹ + K * b0⁻¹ ^ 2
      2 * W * C_div * (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + K * (2 : ℝ) ^ (1 - (l : ℤ))) < η := by
  set b0 : ℝ := denomFloor H S
  have hb0_pos : 0 < b0 := Real.exp_pos _
  set m₀ : ℕ := Nat.ceil (64 * (S + 1) ^ 2)
  have hm₀ : 64 * (S + 1) ^ 2 ≤ (m₀ : ℝ) := Nat.le_ceil _
  set K_max : ℝ :=
    1 + (∑ j ∈ Finset.range (m₀ + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) +
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n
  have hK_max_pos : 0 < K_max := by
    have h1 := one_le_K_bound hS m₀
    have h2 := K_bound_le_of_ge hS hm₀ le_rfl
    linarith
  set C_max : ℝ := b0⁻¹ + K_max * b0⁻¹ ^ 2
  have hC_max_pos : 0 < C_max := by positivity
  -- Choose m ≥ m₀ so that 2 * W * C_max * (2 * (m + 2) * (1 / 2) ^ m) < η / 2
  set m : ℕ := max m₀ (Nat.ceil (72 * W * C_max / η) + 1)
  have hm_ge : m₀ ≤ m := le_max_left _ _
  have hm_real : 64 * (S + 1) ^ 2 ≤ (m : ℝ) := le_trans hm₀ (by exact_mod_cast hm_ge)
  set K : ℝ := K_bound S m
  have hK_ge1 : 1 ≤ K := one_le_K_bound hS m
  have hK_le : K ≤ K_max := K_bound_le_of_ge hS hm₀ hm_ge
  set C_div : ℝ := b0⁻¹ + K * b0⁻¹ ^ 2
  have hC_pos : 0 < C_div := by positivity
  have hC_le : C_div ≤ C_max := by
    dsimp only [C_div, C_max]
    nlinarith [sq_nonneg b0⁻¹]
  have hterm1 : 2 * W * C_div * (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) < η / 2 := by
    have hsq := add_two_sq_le_nine_mul_two_pow m
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hfrac : ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m ≤ 9 / ((m : ℝ) + 2) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2m_pos hm2_pos]
      nlinarith
    have hm_gt : 72 * W * C_max / η < (m : ℝ) + 2 := by
      have h1 : 72 * W * C_max / η ≤ (Nat.ceil (72 * W * C_max / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (72 * W * C_max / η) + 1 : ℕ) ≤ m := le_max_right _ _
      have h2' : (Nat.ceil (72 * W * C_max / η) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
      linarith
    have hbound1 : 2 * W * C_div * (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) ≤
        36 * W * C_max / ((m : ℝ) + 2) := by
      calc 2 * W * C_div * (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m)
          ≤ 2 * W * C_max * (2 * (9 / ((m : ℝ) + 2))) := by
            have hWC : 2 * W * C_div ≤ 2 * W * C_max := by nlinarith
            have hinner : 2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m ≤ 2 * (9 / ((m : ℝ) + 2)) := by
              linarith
            exact mul_le_mul hWC hinner (by positivity) (by positivity)
        _ = 36 * W * C_max / ((m : ℝ) + 2) := by ring
    have hbound2 : 36 * W * C_max / ((m : ℝ) + 2) < η / 2 := by
      rw [div_lt_iff₀ hm2_pos]
      have hmul := (div_lt_iff₀ hη).mp hm_gt
      linarith
    exact lt_of_le_of_lt hbound1 hbound2
  -- Choose l ≥ 1 so that 2 * W * C_div * (K * 2^(1 - l)) < η / 2
  set l : ℕ := max 1 (Nat.ceil (8 * W * C_div * K / η) + 1)
  have hl_ge1 : 1 ≤ l := le_max_left _ _
  have hterm2 : 2 * W * C_div * (K * (2 : ℝ) ^ (1 - (l : ℤ))) < η / 2 := by
    have hl_gt : 8 * W * C_div * K / η < (l : ℝ) := by
      have h1 : 8 * W * C_div * K / η ≤ (Nat.ceil (8 * W * C_div * K / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 * W * C_div * K / η) + 1 : ℕ) ≤ l := le_max_right _ _
      have h2' : (Nat.ceil (8 * W * C_div * K / η) : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast h2
      linarith
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have h2l_ge : (l : ℝ) ≤ (2 : ℝ) ^ l := by
      have hnat : l ≤ 2 ^ l := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hpow_eq : (2 : ℝ) ^ (1 - (l : ℤ)) = 2 / (2 : ℝ) ^ l := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    have hpow_le : (2 : ℝ) ^ (1 - (l : ℤ)) ≤ 2 / (l : ℝ) := by
      rw [hpow_eq]
      exact div_le_div_of_nonneg_left (by norm_num) hl_pos h2l_ge
    have hbound1 : 2 * W * C_div * (K * (2 : ℝ) ^ (1 - (l : ℤ))) ≤
        4 * W * C_div * K / (l : ℝ) := by
      calc 2 * W * C_div * (K * (2 : ℝ) ^ (1 - (l : ℤ)))
          ≤ 2 * W * C_div * (K * (2 / (l : ℝ))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
        _ = 4 * W * C_div * K / (l : ℝ) := by ring
    have hbound2 : 4 * W * C_div * K / (l : ℝ) < η / 2 := by
      rw [div_lt_iff₀ hl_pos]
      have hmul := (div_lt_iff₀ hη).mp hl_gt
      linarith
    exact lt_of_le_of_lt hbound1 hbound2
  refine ⟨m, l, hm_real, hl_ge1, ?_⟩
  dsimp only
  linarith

/-- Stage Taylor truncation order `m ≥ 64(S + 1)²` at `(k, σ, p)`. -/
noncomputable def stageM (k σ : ℝ) (p : ℕ) : ℕ :=
  Classical.choose
    (exists_stageM_L (S := (stageS k σ p : ℝ)) (W := (stageW k σ p : ℝ))
      (H := (HParam σ : ℝ)) (η := stageEta p)
      (Nat.cast_nonneg _) (Nat.cast_pos.mpr (stageW_pos k σ p)) (stageEta_pos p))

/-- Stage bit precision `l ≥ 1` at `(k, σ, p)`. -/
noncomputable def stageL (k σ : ℝ) (p : ℕ) : ℕ :=
  Classical.choose
    (Classical.choose_spec
      (exists_stageM_L (S := (stageS k σ p : ℝ)) (W := (stageW k σ p : ℝ))
        (H := (HParam σ : ℝ)) (η := stageEta p)
        (Nat.cast_nonneg _) (Nat.cast_pos.mpr (stageW_pos k σ p)) (stageEta_pos p)))

/-- Stage uniform derivative norm bound `K = K_bound S m`. -/
noncomputable def stageK (k σ : ℝ) (p : ℕ) : ℝ :=
  K_bound (stageS k σ p : ℝ) (stageM k σ p)

/-- Stage denominator floor `b₀ = denomFloor H S`. -/
noncomputable def stageB0 (k σ : ℝ) (p : ℕ) : ℝ :=
  denomFloor (HParam σ : ℝ) (stageS k σ p : ℝ)

/-- Stage clipped-division amplification factor `C = b₀⁻¹ + K * b₀⁻²`. -/
noncomputable def stageC (k σ : ℝ) (p : ℕ) : ℝ :=
  (stageB0 k σ p)⁻¹ + stageK k σ p * (stageB0 k σ p)⁻¹ ^ 2

lemma stageM_ge (k σ : ℝ) (p : ℕ) :
    64 * ((stageS k σ p : ℝ) + 1) ^ 2 ≤ (stageM k σ p : ℝ) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (exists_stageM_L (S := (stageS k σ p : ℝ)) (W := (stageW k σ p : ℝ))
        (H := (HParam σ : ℝ)) (η := stageEta p)
        (Nat.cast_nonneg _) (Nat.cast_pos.mpr (stageW_pos k σ p)) (stageEta_pos p)))).1

lemma stageL_ge_one (k σ : ℝ) (p : ℕ) : 1 ≤ stageL k σ p :=
  (Classical.choose_spec
    (Classical.choose_spec
      (exists_stageM_L (S := (stageS k σ p : ℝ)) (W := (stageW k σ p : ℝ))
        (H := (HParam σ : ℝ)) (η := stageEta p)
        (Nat.cast_nonneg _) (Nat.cast_pos.mpr (stageW_pos k σ p)) (stageEta_pos p)))).2.1

lemma stageB0_pos (k σ : ℝ) (p : ℕ) : 0 < stageB0 k σ p :=
  Real.exp_pos _

lemma stageK_ge_one (k σ : ℝ) (p : ℕ) : 1 ≤ stageK k σ p :=
  one_le_K_bound (Nat.cast_nonneg _) _

lemma stageM_L_err_lt_eta (k σ : ℝ) (p : ℕ) :
    2 * (stageW k σ p : ℝ) * stageC k σ p *
      (2 * ((stageM k σ p : ℝ) + 2) * (1 / 2 : ℝ) ^ stageM k σ p +
        stageK k σ p * (2 : ℝ) ^ (1 - (stageL k σ p : ℤ))) < stageEta p :=
  (Classical.choose_spec
    (Classical.choose_spec
      (exists_stageM_L (S := (stageS k σ p : ℝ)) (W := (stageW k σ p : ℝ))
        (H := (HParam σ : ℝ)) (η := stageEta p)
        (Nat.cast_nonneg _) (Nat.cast_pos.mpr (stageW_pos k σ p)) (stageEta_pos p)))).2.2

/-! ### Section 3: Dyadic code rectangles, midpoint representative, and membership -/

/-- Index of a dyadic code rectangle on the first `m + 1` coordinates at bit depth `l`. -/
abbrev RectIdx (m l : ℕ) := Fin (m + 1) → Fin (2 ^ l)

/-- Midpoint of the `idx`-th dyadic subinterval of `[-1, 1]` at bit depth `l`. -/
noncomputable def repCoord (l : ℕ) (idx : Fin (2 ^ l)) : ℝ :=
  -1 + (2 * (idx.val : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ))

/-- Representative code of rectangle `r`: midpoint on `0 ≤ j ≤ m`, zero for `j > m`. -/
noncomputable def repCode (m l : ℕ) (r : RectIdx m l) (j : ℕ) : ℝ :=
  if h : j < m + 1 then repCoord l (r ⟨j, h⟩) else 0

/-- Every midpoint coordinate lies in `[-1, 1]`. -/
lemma repCoord_mem_Icc (l : ℕ) (idx : Fin (2 ^ l)) :
    repCoord l idx ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold repCoord
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  have hlow : (0 : ℝ) ≤ (2 * (idx.val : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  have hnat : 2 * idx.val + 1 ≤ 2 * 2 ^ l := by
    have hlt : idx.val < 2 ^ l := idx.isLt
    omega
  have hreal : (2 * (idx.val : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ l := by exact_mod_cast hnat
  have hhigh : (2 * (idx.val : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ)) ≤ 2 := by
    calc (2 * (idx.val : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ))
        ≤ (2 * (2 : ℝ) ^ l) * (2 : ℝ) ^ (-(l : ℤ)) :=
          mul_le_mul_of_nonneg_right hreal (le_of_lt hpow_pos)
      _ = 2 := by
          rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  constructor <;> linarith

/-- Every rectangle representative code lies in `CodeCube`. -/
theorem repCode_mem_codeCube (m l : ℕ) (r : RectIdx m l) :
    repCode m l r ∈ CodeCube := by
  intro j _
  unfold repCode
  split_ifs with h
  · exact repCoord_mem_Icc l (r ⟨j, h⟩)
  · exact ⟨by norm_num, by norm_num⟩

/-- Membership of a code `c` in the dyadic rectangle `r` of half-width `2^(-l)` on `0 ≤ j ≤ m`. -/
def inRect (m l : ℕ) (c : ℕ → ℝ) (r : RectIdx m l) : Prop :=
  ∀ j : Fin (m + 1), |c j - repCode m l r j| ≤ (2 : ℝ) ^ (-(l : ℤ))

/-- Every representative code belongs to its own rectangle. -/
theorem inRect_repCode (m l : ℕ) (r : RectIdx m l) :
    inRect m l (repCode m l r) r := by
  intro j
  simp only [sub_self, abs_zero]
  positivity

/-- The dyadic rectangles cover the entire `CodeCube`. -/
theorem exists_inRect (m l : ℕ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    ∃ r : RectIdx m l, inRect m l c r := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have h2l_pos : 0 < 2 ^ l := Nat.two_pow_pos l
  have hcoord : ∀ j : Fin (m + 1),
      ∃ idx : Fin (2 ^ l), |c j - repCoord l idx| ≤ (2 : ℝ) ^ (-(l : ℤ)) := by
    intro j
    have hcj : c j ∈ Set.Icc (-1 : ℝ) 1 := hc j (Set.mem_univ _)
    set x : ℝ := (c j + 1) / 2 * (2 : ℝ) ^ l
    have hx0 : 0 ≤ x := by
      have : 0 ≤ c j + 1 := by linarith [hcj.1]
      positivity
    have hx1 : x ≤ (2 : ℝ) ^ l := by
      have : (c j + 1) / 2 ≤ 1 := by linarith [hcj.2]
      dsimp only [x]
      nlinarith
    set i : ℕ := min (Nat.floor x) (2 ^ l - 1)
    have hi_lt : i < 2 ^ l := by
      have : i ≤ 2 ^ l - 1 := min_le_right _ _
      omega
    refine ⟨⟨i, hi_lt⟩, ?_⟩
    have hmid : |x - ((i : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hlt : x < (2 : ℝ) ^ l
      · have hfl_lt : Nat.floor x < 2 ^ l := by
          rw [Nat.floor_lt hx0]
          exact_mod_cast hlt
        have hi_eq : i = Nat.floor x := min_eq_left (by omega)
        rw [hi_eq]
        have hlo : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
        have hhi : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
        rw [abs_le]
        constructor <;> linarith
      · have hx_eq : x = (2 : ℝ) ^ l := le_antisymm hx1 (le_of_not_gt hlt)
        have hfl_eq : Nat.floor x = 2 ^ l := by
          rw [hx_eq]
          exact_mod_cast Nat.floor_natCast (2 ^ l)
        have hi_eq : i = 2 ^ l - 1 := by
          dsimp only [i]
          rw [hfl_eq]
          omega
        have hi_real : (i : ℝ) + 1 = (2 : ℝ) ^ l := by
          rw [hi_eq]
          have : 2 ^ l - 1 + 1 = 2 ^ l := by omega
          exact_mod_cast this
        rw [hx_eq, abs_le]
        constructor <;> linarith
    have hdiff : c j - repCoord l ⟨i, hi_lt⟩ =
        (x - ((i : ℝ) + 1 / 2)) * (2 * (2 : ℝ) ^ (-(l : ℤ))) := by
      unfold repCoord
      dsimp only [x]
      rw [zpow_neg, zpow_natCast]
      have hne : (2 : ℝ) ^ l ≠ 0 := ne_of_gt hpow_pos
      field_simp [hne]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ (-(l : ℤ)))]
    calc |x - ((i : ℝ) + 1 / 2)| * (2 * (2 : ℝ) ^ (-(l : ℤ)))
        ≤ (1 / 2) * (2 * (2 : ℝ) ^ (-(l : ℤ))) :=
          mul_le_mul_of_nonneg_right hmid (by positivity)
      _ = (2 : ℝ) ^ (-(l : ℤ)) := by ring
  choose r hr using hcoord
  refine ⟨r, fun j => ?_⟩
  unfold repCode
  simp only [j.isLt, ↓reduceDIte]
  exact hr j

/-! ### Section 4: Truncation error `< η` (Section 2.3) -/

/-- Truncated second-stage risk `R_trunc B H R c t = ∫_{|v| ≤ R} (t - g_c(t + v))² dN(0,1)`. -/
noncomputable def R_trunc (B H R : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in Set.Icc (-R) R, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss

/-- Truncated pointwise conditional loss `Q_trunc k B H R c x t = k(t - x)² + R_trunc(t)`. -/
noncomputable def Q_trunc (k B H R : ℝ) (c : ℕ → ℝ) (x t : ℝ) : ℝ :=
  k * (t - x) ^ 2 + R_trunc B H R c t

/-- Restricted truncated minimal loss `m_trunc k B H R T c x = inf_{|t| ≤ T} Q_trunc(x, t)`. -/
noncomputable def m_trunc (k B H R T : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf ((Q_trunc k B H R c x) '' Set.Icc (-T) T)

/-- Truncated value functional `M_trunc k σ B H R T c = ∫_{|u| ≤ R} m_trunc(σ u) dN(0,1)`. -/
noncomputable def M_trunc (k σ B H R T : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∫ u in Set.Icc (-R) R, m_trunc k B H R T c (σ * u) ∂stdGauss

lemma R_trunc_nonneg (B H R : ℝ) (c : ℕ → ℝ) (t : ℝ) : 0 ≤ R_trunc B H R c t :=
  setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)

lemma Q_trunc_nonneg {k : ℝ} (hk : 0 ≤ k) (B H R : ℝ) (c : ℕ → ℝ) (x t : ℝ) :
    0 ≤ Q_trunc k B H R c x t :=
  add_nonneg (mul_nonneg hk (sq_nonneg _)) (R_trunc_nonneg B H R c t)

lemma m_trunc_nonneg {k T : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) (B H R : ℝ) (c : ℕ → ℝ) (x : ℝ) :
    0 ≤ m_trunc k B H R T c x := by
  unfold m_trunc
  refine le_csInf ⟨Q_trunc k B H R c x 0, 0, ⟨by linarith, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  exact Q_trunc_nonneg hk B H R c x t

/-- Helper: complement of `[-R, R]` is `{z | R < |z|}`. -/
lemma compl_Icc_neg_eq (R : ℝ) :
    (Set.Icc (-R) R)ᶜ = {z : ℝ | R < |z|} := by
  ext z
  simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]

/-- Helper: integrability of `v ↦ (t - g_c B H c (t + v))²` under `stdGauss`. -/
lemma integrable_risk_integrand {B : ℝ} (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (t : ℝ) :
    Integrable (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) stdGauss := by
  have hcont : Continuous (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) :=
    (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
  have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
    (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact risk_integrand_le_majorant hB (abs_nonneg t) H c le_rfl v

/-- Section 2.3 risk truncation error bound:
for `|t| ≤ T`, `0 ≤ R_c B H c t - R_trunc B H R c t ≤ (54 T² + 6 B² + 36) exp(-R² / 4)`. -/
theorem R_c_sub_R_trunc_le {B R T : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (_hT : 0 ≤ T) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) {t : ℝ} (ht : |t| ≤ T) :
    0 ≤ R_c B H c t - R_trunc B H R c t ∧
    R_c B H c t - R_trunc B H R c t ≤ (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by
  have hint := integrable_risk_integrand hB H hc t
  have hsplit : R_c B H c t =
      R_trunc B H R c t +
        ∫ v in {v : ℝ | R < |v|}, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss := by
    unfold R_c R_trunc
    rw [← compl_Icc_neg_eq R]
    exact (integral_add_compl measurableSet_Icc hint).symm
  have hdiff : R_c B H c t - R_trunc B H R c t =
      ∫ v in {v : ℝ | R < |v|}, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss := by linarith
  rw [hdiff]
  set S : Set ℝ := {v : ℝ | R < |v|}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  constructor
  · exact setIntegral_nonneg hS_meas (fun _ _ => sq_nonneg _)
  · have hpt : ∀ v : ℝ, (t - g_c B H c (t + v)) ^ 2 ≤ 27 * T ^ 2 + 3 * B ^ 2 + 12 * v ^ 2 := by
      intro v
      have hg : |g_c B H c (t + v)| ≤ 2 * |t + v| + B := abs_clippedDecoder_le hB H _ _ _
      have habs : |t - g_c B H c (t + v)| ≤ 3 * T + B + 2 * |v| := by
        have h1 : |t - g_c B H c (t + v)| ≤ |t| + |g_c B H c (t + v)| := abs_sub _ _
        have h2 : |t + v| ≤ |t| + |v| := abs_add_le _ _
        linarith
      have hsq1 : (t - g_c B H c (t + v)) ^ 2 ≤ (3 * T + B + 2 * |v|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 : (3 * T + B + 2 * |v|) ^ 2 ≤ 3 * (3 * T) ^ 2 + 3 * B ^ 2 + 3 * (2 * |v|) ^ 2 := by
        nlinarith [sq_nonneg (3 * T - B), sq_nonneg (3 * T - 2 * |v|), sq_nonneg (B - 2 * |v|)]
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith
    have hmaj_int : IntegrableOn (fun v : ℝ => 27 * T ^ 2 + 3 * B ^ 2 + 12 * v ^ 2) S stdGauss :=
      ((integrable_const (27 * T ^ 2 + 3 * B ^ 2)).add (integrable_sq_stdGauss.const_mul 12)).integrableOn
    have hint_le :
        ∫ v in S, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss ≤
          ∫ v in S, (27 * T ^ 2 + 3 * B ^ 2 + 12 * v ^ 2) ∂stdGauss :=
      setIntegral_mono_on hint.integrableOn hmaj_int hS_meas (fun v _ => hpt v)
    have hcalc :
        ∫ v in S, (27 * T ^ 2 + 3 * B ^ 2 + 12 * v ^ 2) ∂stdGauss =
          (27 * T ^ 2 + 3 * B ^ 2) * (stdGauss S).toReal + 12 * ∫ v in S, v ^ 2 ∂stdGauss := by
      rw [integral_add (integrableOn_const (hs := measure_ne_top _ _))
            (integrable_sq_stdGauss.const_mul 12).integrableOn,
          setIntegral_const, smul_eq_mul, mul_comm, Measure.real, integral_const_mul]
    have hprob := stdGauss_tail_prob_le hR
    have hsq := stdGauss_tail_sq_integral_le hR
    have hnn : 0 ≤ 27 * T ^ 2 + 3 * B ^ 2 := by positivity
    calc ∫ v in S, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss
        ≤ (27 * T ^ 2 + 3 * B ^ 2) * (stdGauss S).toReal + 12 * ∫ v in S, v ^ 2 ∂stdGauss := by
          linarith
      _ ≤ (27 * T ^ 2 + 3 * B ^ 2) * (2 * Real.exp (-R ^ 2 / 4)) +
            12 * (3 * Real.exp (-R ^ 2 / 4)) := by
          nlinarith
      _ = (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by ring

/-- Continuity of `t ↦ R_trunc B H R c t` on `ℝ` for `B ≥ 0`, `c ∈ CodeCube`. -/
lemma continuous_R_trunc_in_t {B : ℝ} (hB : 0 ≤ B) (H R : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (R_trunc B H R c) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set M : ℝ := |t₀| + 1
  have hM : 0 ≤ M := by positivity
  have hcont_Icc : ContinuousOn (R_trunc B H R c) (Set.Icc (-M) M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    unfold R_trunc
    refine MeasureTheory.continuous_of_dominated
      (μ := stdGauss.restrict (Set.Icc (-R) R))
      (F := fun (t : ↥(Set.Icc (-M) M)) (v : ℝ) => (t.1 - g_c B H c (t.1 + v)) ^ 2)
      (bound := fun v : ℝ => 2 * (3 * M + B) ^ 2 + 8 * v ^ 2) ?_ ?_ ?_ ?_
    · intro t
      have hcont : Continuous (fun v : ℝ => (t.1 - g_c B H c (t.1 + v)) ^ 2) :=
        (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
      exact hcont.aestronglyMeasurable
    · intro t
      refine Filter.Eventually.of_forall (fun v => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB hM H c (abs_le.mpr t.2) v
    · exact ((integrable_const (2 * (3 * M + B) ^ 2)).add
        (integrable_sq_stdGauss.const_mul 8)).integrableOn
    · refine Filter.Eventually.of_forall (fun v => ?_)
      have hgc : Continuous (fun t : ↥(Set.Icc (-M) M) => g_c B H c (t.1 + v)) :=
        (continuous_g_c_in_y B H hc).comp (continuous_subtype_val.add continuous_const)
      exact (continuous_subtype_val.sub hgc).pow 2
  exact hcont_Icc.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))

/-- Continuity of `x ↦ m_trunc k B H R T c x` on `ℝ` for `B ≥ 0`, `T ≥ 0`, `c ∈ CodeCube`. -/
lemma continuous_m_trunc_in_x {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (k H R : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (m_trunc k B H R T c) := by
  rw [← continuousOn_univ]
  have hK : IsCompact (Set.Icc (-T) T) := isCompact_Icc
  have hKne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
  have hQ : ContinuousOn (Function.uncurry (fun x t => Q_trunc k B H R c x t))
      (Set.univ ×ˢ Set.Icc (-T) T) := by
    have h1 : Continuous (fun p : ℝ × ℝ => k * (p.2 - p.1) ^ 2) :=
      continuous_const.mul ((continuous_snd.sub continuous_fst).pow 2)
    have h2 : Continuous (fun p : ℝ × ℝ => R_trunc B H R c p.2) :=
      (continuous_R_trunc_in_t hB H R hc).comp continuous_snd
    exact (h1.add h2).continuousOn
  exact continuousOn_sInf_compact hK hKne hQ

/-- Helper: monotonicity of `sInf` of images on a nonempty set. -/
lemma sInf_image_le_sInf_image {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → ℝ} (hf_bdd : BddBelow (f '' s)) (hle : ∀ a ∈ s, f a ≤ g a) :
    sInf (f '' s) ≤ sInf (g '' s) := by
  refine le_csInf (hs.image g) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact le_trans (csInf_le hf_bdd ⟨a, ha, rfl⟩) (hle a ha)

/-- Helper: `sInf (f '' s) ≤ sInf (g '' s) + ε` when `f ≤ g + ε` on nonempty `s` and `f '' s` is bounded below. -/
lemma sInf_image_le_sInf_image_add {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → ℝ} {ε : ℝ} (hf_bdd : BddBelow (f '' s)) (hle : ∀ a ∈ s, f a ≤ g a + ε) :
    sInf (f '' s) ≤ sInf (g '' s) + ε := by
  have hsub : sInf (f '' s) - ε ≤ sInf (g '' s) := by
    refine le_csInf (hs.image g) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hfa : sInf (f '' s) ≤ f a := csInf_le hf_bdd ⟨a, ha, rfl⟩
    have hga := hle a ha
    linarith
  linarith

/-- Helper: integrability of `u ↦ m_c k B H c (σ * u)` under `stdGauss`. -/
lemma integrable_m_c_stdGauss {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (σ H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Integrable (fun u : ℝ => m_c k B H c (σ * u)) stdGauss := by
  have hcont : Continuous (fun u : ℝ => m_c k B H c (σ * u)) :=
    (continuous_m_c_in_x hk hB H hc).comp (continuous_const.mul continuous_id)
  have hmaj : Integrable (fun u : ℝ => k * σ ^ 2 * u ^ 2 + (8 + 2 * B ^ 2)) stdGauss :=
    (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (m_c_nonneg (le_of_lt hk) B H c (σ * u))]
  have hle := m_c_le (le_of_lt hk) hB H hc (σ * u)
  have hsq : k * (σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
  linarith

/-- Section 2.3 value truncation error bound `< η`:
for `k > 0, σ > 0, c ∈ CodeCube`, at the stage parameters `(B, H, R, T)`,
`0 ≤ M_val k σ B H c - M_trunc k σ B H R T c < stageEta p`. -/
theorem M_val_sub_M_trunc_lt_eta {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let T := (stageT k σ p : ℝ)
    0 ≤ M_val k σ B H c - M_trunc k σ B H R T c ∧
    M_val k σ B H c - M_trunc k σ B H R T c < stageEta p := by
  intro B H R T
  have hB : 0 ≤ B := BParam_nonneg σ
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hT : 0 ≤ T := Nat.cast_nonneg _
  set δ_R : ℝ := (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4)
  have hδ_R_nn : 0 ≤ δ_R := by positivity
  -- Pointwise comparison of m_c and m_trunc for |u| ≤ R
  have hpt : ∀ u ∈ Set.Icc (-R) R,
      m_trunc k B H R T c (σ * u) ≤ m_c k B H c (σ * u) ∧
      m_c k B H c (σ * u) ≤ m_trunc k B H R T c (σ * u) + δ_R := by
    intro u hu
    have hu_abs : |u| ≤ R := abs_le.mpr hu
    have hx_le : 2 * |σ * u| + Real.sqrt ((8 + 2 * B ^ 2) / k) ≤ T := by
      have hTgt := stageT_gt hk hσ p
      have hsu : |σ * u| ≤ σ * R := by
        rw [abs_mul, abs_of_pos hσ]
        exact mul_le_mul_of_nonneg_left hu_abs (le_of_lt hσ)
      have hD : 8 + 2 * B ^ 2 = DParam σ := rfl
      rw [hD]
      linarith
    rw [m_c_eq_sInf_Icc hk hB H hc (σ * u) T hx_le]
    unfold m_trunc
    have hKne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
    have hQt_bdd : BddBelow ((Q_trunc k B H R c (σ * u)) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) B H R c (σ * u) t⟩
    have hQc_bdd : BddBelow ((Q_c k B H c (σ * u)) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H c (σ * u) t⟩
    constructor
    · refine sInf_image_le_sInf_image hKne hQt_bdd (fun t ht => ?_)
      have hRdiff := (R_c_sub_R_trunc_le hB hR hT H hc (abs_le.mpr ht)).1
      unfold Q_trunc Q_c condLoss
      linarith
    · refine sInf_image_le_sInf_image_add hKne hQc_bdd (fun t ht => ?_)
      have hRdiff := (R_c_sub_R_trunc_le hB hR hT H hc (abs_le.mpr ht)).2
      unfold Q_trunc Q_c condLoss
      linarith
  -- Split M_val into interior |u| ≤ R and tail |u| > R
  have hint_mc := integrable_m_c_stdGauss hk hB σ H hc
  have hsplit : M_val k σ B H c =
      (∫ u in Set.Icc (-R) R, m_c k B H c (σ * u) ∂stdGauss) +
        (∫ u in {u : ℝ | R < |u|}, m_c k B H c (σ * u) ∂stdGauss) := by
    unfold M_val
    rw [← compl_Icc_neg_eq R]
    exact (integral_add_compl measurableSet_Icc hint_mc).symm
  have hint_mt : IntegrableOn (fun u : ℝ => m_trunc k B H R T c (σ * u)) (Set.Icc (-R) R) stdGauss := by
    have hcont : Continuous (fun u : ℝ => m_trunc k B H R T c (σ * u)) :=
      (continuous_m_trunc_in_x hB hT k H R hc).comp (continuous_const.mul continuous_id)
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hinner_ge : M_trunc k σ B H R T c ≤ ∫ u in Set.Icc (-R) R, m_c k B H c (σ * u) ∂stdGauss :=
    setIntegral_mono_on hint_mt hint_mc.integrableOn measurableSet_Icc (fun u hu => (hpt u hu).1)
  have hinner_le :
      (∫ u in Set.Icc (-R) R, m_c k B H c (σ * u) ∂stdGauss) - M_trunc k σ B H R T c ≤ δ_R := by
    unfold M_trunc
    rw [← integral_sub hint_mc.integrableOn hint_mt]
    have h1 : ∫ u in Set.Icc (-R) R, (m_c k B H c (σ * u) - m_trunc k B H R T c (σ * u)) ∂stdGauss ≤
        ∫ _ in Set.Icc (-R) R, δ_R ∂stdGauss :=
      setIntegral_mono_on (hint_mc.integrableOn.sub hint_mt)
        (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc
        (fun u hu => by linarith [(hpt u hu).2])
    have h2 : ∫ _ in Set.Icc (-R) R, δ_R ∂stdGauss ≤ δ_R := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
        have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at hle
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      nlinarith
    linarith
  set S_tail : Set ℝ := {u : ℝ | R < |u|}
  have hS_meas : MeasurableSet S_tail := measurableSet_lt measurable_const continuous_abs.measurable
  have htail_nn : 0 ≤ ∫ u in S_tail, m_c k B H c (σ * u) ∂stdGauss :=
    setIntegral_nonneg hS_meas (fun u _ => m_c_nonneg (le_of_lt hk) B H c (σ * u))
  have htail_le :
      ∫ u in S_tail, m_c k B H c (σ * u) ∂stdGauss ≤
        (3 * k * σ ^ 2 + 2 * DParam σ) * Real.exp (-R ^ 2 / 4) := by
    have hmaj : IntegrableOn (fun u : ℝ => k * σ ^ 2 * u ^ 2 + DParam σ) S_tail stdGauss :=
      ((integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)).integrableOn
    have h1 : ∫ u in S_tail, m_c k B H c (σ * u) ∂stdGauss ≤
        ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss := by
      refine setIntegral_mono_on hint_mc.integrableOn hmaj hS_meas (fun u _ => ?_)
      have hle := m_c_le (le_of_lt hk) hB H hc (σ * u)
      have hsq : k * (σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
      have hD : 8 + 2 * B ^ 2 = DParam σ := rfl
      linarith
    have h2 : ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss =
        k * σ ^ 2 * (∫ u in S_tail, u ^ 2 ∂stdGauss) + DParam σ * (stdGauss S_tail).toReal := by
      rw [integral_add (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
      ring
    have hprob := stdGauss_tail_prob_le hR
    have hsq := stdGauss_tail_sq_integral_le hR
    have hD_nn : 0 ≤ DParam σ := le_of_lt (DParam_pos σ)
    have hkσ_nn : 0 ≤ k * σ ^ 2 := by positivity
    nlinarith
  constructor
  · linarith
  · have htot := stageR_T_tail_lt_eta hk hσ p
    dsimp only [δ_R] at hinner_le
    linarith

/-- Section 2.3 tail cost bound for any measurable truncated encoder `f`:
if `|f (σ * u)| ≤ T` on `|u| ≤ R` and `f (σ * u) = 0` on `|u| > R`, then `(f, g_c B H c)` is
admissible and the omitted `|u| > R` and `|v| > R` parts of `witsCost k σ f (g_c B H c)`
sum to `< stageEta p`. -/
theorem witsCost_sub_trunc_lt_eta {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_in : ∀ u : ℝ, |u| ≤ (stageR k σ p : ℝ) → |f (σ * u)| ≤ (stageT k σ p : ℝ))
    (hf_out : ∀ u : ℝ, (stageR k σ p : ℝ) < |u| → f (σ * u) = 0) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    Admissible σ f (g_c B H c) ∧
    0 ≤ witsCost k σ f (g_c B H c) -
      ∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss ∧
    witsCost k σ f (g_c B H c) -
      ∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss < stageEta p := by
  intro B H R
  set T : ℝ := (stageT k σ p : ℝ)
  have hB : 0 ≤ B := BParam_nonneg σ
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hf_all : ∀ u : ℝ, |f (σ * u)| ≤ T := by
    intro u
    by_cases hu : |u| ≤ R
    · exact hf_in u hu
    · rw [hf_out u (lt_of_not_ge hu), abs_zero]
      exact hT
  have hg_meas : Measurable (g_c B H c) := (continuous_g_c_in_y B H hc).measurable
  have hadm : Admissible σ f (g_c B H c) := by
    refine ⟨hf_meas, hg_meas, ?_, ?_⟩
    · have hmaj : Integrable (fun u : ℝ => 2 * T ^ 2 + 2 * σ ^ 2 * u ^ 2) stdGauss :=
        (integrable_const _).add (integrable_sq_stdGauss.const_mul _)
      refine hmaj.mono'
        (((hf_meas.comp (measurable_const.mul measurable_id)).sub
          (measurable_const.mul measurable_id)).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have habs : |f (σ * u)| ^ 2 = (f (σ * u)) ^ 2 := sq_abs _
      have hsq : (f (σ * u)) ^ 2 ≤ T ^ 2 := by
        rw [← habs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_all u) 2
      nlinarith [sq_nonneg (f (σ * u) + σ * u)]
    · have hf1 : Measurable (fun q : ℝ × ℝ => f (σ * q.1)) :=
        hf_meas.comp (measurable_const.mul measurable_fst)
      have hmeas_prod : Measurable (fun q : ℝ × ℝ =>
          (f (σ * q.1) - g_c B H c (f (σ * q.1) + q.2)) ^ 2) :=
        (hf1.sub (hg_meas.comp (hf1.add measurable_snd))).pow_const 2
      have hmaj : Integrable (fun q : ℝ × ℝ => 2 * (3 * T + B) ^ 2 + 8 * q.2 ^ 2) stdGaussProd :=
        (integrable_const _).add ((integrable_sq_stdGauss.comp_snd stdGauss).const_mul 8)
      refine hmaj.mono' hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact risk_integrand_le_majorant hB hT H c (hf_all q.1) q.2
  have hcost_int : Integrable (costIntegrand k σ f (g_c B H c)) stdGaussProd := by
    unfold costIntegrand
    exact ((hadm.2.2.1.comp_fst stdGauss).const_mul k).add hadm.2.2.2
  have hwits_eq : witsCost k σ f (g_c B H c) =
      ∫ u : ℝ, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss := by
    unfold witsCost stdGaussProd
    rw [integral_prod _ hcost_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold costIntegrand Q_c condLoss R_c
    have hv_int := integrable_risk_integrand hB H hc (f (σ * u))
    dsimp only
    rw [integral_add (integrable_const _) hv_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hQ_int : Integrable (fun u : ℝ => Q_c k B H c (σ * u) (f (σ * u))) stdGauss := by
    have h1 := hadm.2.2.1.const_mul k
    have h2 : Integrable (fun u : ℝ => R_c B H c (f (σ * u))) stdGauss := by
      have hm : Measurable (fun u : ℝ => R_c B H c (f (σ * u))) :=
        (continuous_R_c_in_t hB H hc).measurable.comp (hf_meas.comp (measurable_const.mul measurable_id))
      have hmaj : Integrable (fun _ : ℝ => 2 * (3 * T + B) ^ 2 + 8) stdGauss := integrable_const _
      refine hmaj.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (R_c_nonneg B H c _)]
      unfold R_c
      calc ∫ v : ℝ, (f (σ * u) - g_c B H c (f (σ * u) + v)) ^ 2 ∂stdGauss
          ≤ ∫ v : ℝ, (2 * (3 * T + B) ^ 2 + 8 * v ^ 2) ∂stdGauss :=
            integral_mono (integrable_risk_integrand hB H hc _)
              ((integrable_const _).add (integrable_sq_stdGauss.const_mul 8))
              (fun v => risk_integrand_le_majorant hB hT H c (hf_all u) v)
        _ = 2 * (3 * T + B) ^ 2 + 8 := by
            rw [integral_add (integrable_const _) (integrable_sq_stdGauss.const_mul 8),
                integral_const, integral_const_mul, integral_sq_stdGauss]
            simp [Measure.real, measure_univ]
    exact h1.add h2
  have hQt_int : IntegrableOn (fun u : ℝ => Q_trunc k B H R c (σ * u) (f (σ * u)))
      (Set.Icc (-R) R) stdGauss := by
    have hm : Measurable (fun u : ℝ => Q_trunc k B H R c (σ * u) (f (σ * u))) := by
      have hf1 : Measurable (fun u : ℝ => f (σ * u)) := hf_meas.comp (measurable_const.mul measurable_id)
      exact (measurable_const.mul ((hf1.sub (measurable_const.mul measurable_id)).pow_const 2)).add
        ((continuous_R_trunc_in_t hB H R hc).measurable.comp hf1)
    refine hQ_int.integrableOn.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Q_trunc_nonneg (le_of_lt hk) B H R c _ _)]
    have hle := (R_c_sub_R_trunc_le hB hR hT H hc (hf_all u)).1
    unfold Q_trunc Q_c condLoss
    linarith
  have hsplit : witsCost k σ f (g_c B H c) -
      ∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss =
      (∫ u in Set.Icc (-R) R, (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss) +
      (∫ u in {u : ℝ | R < |u|}, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss) := by
    rw [hwits_eq, ← integral_add_compl measurableSet_Icc hQ_int, compl_Icc_neg_eq R]
    have hsub :
        (∫ u in Set.Icc (-R) R, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss) -
        (∫ u in Set.Icc (-R) R, Q_trunc k B H R c (σ * u) (f (σ * u)) ∂stdGauss) =
        ∫ u in Set.Icc (-R) R, (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss := by
      rw [← integral_sub hQ_int.integrableOn hQt_int]
      refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
      unfold Q_c condLoss Q_trunc
      ring
    linarith
  set S_tail : Set ℝ := {u : ℝ | R < |u|}
  have hS_meas : MeasurableSet S_tail := measurableSet_lt measurable_const continuous_abs.measurable
  have hpart1_nn : 0 ≤ ∫ u in Set.Icc (-R) R,
      (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => (R_c_sub_R_trunc_le hB hR hT H hc (hf_all u)).1)
  have hpart2_nn : 0 ≤ ∫ u in S_tail, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss :=
    setIntegral_nonneg hS_meas (fun u _ => Q_c_nonneg (le_of_lt hk) B H c _ _)
  have hpart1_le :
      ∫ u in Set.Icc (-R) R, (R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) ∂stdGauss ≤
        (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by
    have hdiff_int : IntegrableOn
        (fun u : ℝ => R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u)))
        (Set.Icc (-R) R) stdGauss := by
      have heq : (fun u : ℝ => R_c B H c (f (σ * u)) - R_trunc B H R c (f (σ * u))) =
          fun u => Q_c k B H c (σ * u) (f (σ * u)) - Q_trunc k B H R c (σ * u) (f (σ * u)) := by
        ext u; unfold Q_c condLoss Q_trunc; ring
      rw [heq]
      exact hQ_int.integrableOn.sub hQt_int
    have h1 := setIntegral_mono_on hdiff_int (integrableOn_const (hs := measure_ne_top _ _))
      measurableSet_Icc (fun u _ => (R_c_sub_R_trunc_le hB hR hT H hc (hf_all u)).2)
    have h2 : ∫ _ in Set.Icc (-R) R, ((54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4)) ∂stdGauss ≤
        (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
        have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at hle
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      have hnn : 0 ≤ (54 * T ^ 2 + 6 * B ^ 2 + 36) * Real.exp (-R ^ 2 / 4) := by positivity
      nlinarith
    linarith
  have hpart2_le :
      ∫ u in S_tail, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss ≤
        (3 * k * σ ^ 2 + 2 * DParam σ) * Real.exp (-R ^ 2 / 4) := by
    have hmaj : IntegrableOn (fun u : ℝ => k * σ ^ 2 * u ^ 2 + DParam σ) S_tail stdGauss :=
      ((integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const _)).integrableOn
    have h1 : ∫ u in S_tail, Q_c k B H c (σ * u) (f (σ * u)) ∂stdGauss ≤
        ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss := by
      refine setIntegral_mono_on hQ_int.integrableOn hmaj hS_meas (fun u hu => ?_)
      rw [hf_out u hu]
      unfold Q_c condLoss
      have hR0 : R_c B H c 0 ≤ DParam σ := R_c_zero_le hB H hc
      have hsq : k * (0 - σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
      linarith
    have h2 : ∫ u in S_tail, (k * σ ^ 2 * u ^ 2 + DParam σ) ∂stdGauss =
        k * σ ^ 2 * (∫ u in S_tail, u ^ 2 ∂stdGauss) + DParam σ * (stdGauss S_tail).toReal := by
      rw [integral_add (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
      ring
    have hprob := stdGauss_tail_prob_le hR
    have hsq := stdGauss_tail_sq_integral_le hR
    have hD_nn : 0 ≤ DParam σ := le_of_lt (DParam_pos σ)
    have hkσ_nn : 0 ≤ k * σ ^ 2 := by positivity
    nlinarith
  refine ⟨hadm, ?_, ?_⟩
  · linarith
  · have htot := stageR_T_tail_lt_eta hk hσ p
    linarith

/-! ### Section 5: Rectangle replacement error `< η` (Section 2.3) -/

/-- Closed-form sum `∑' r : ℕ, (r : ℝ) * (1 / 2)^r = 2`. -/
lemma tsum_nat_mul_half_pow :
    (∑' r : ℕ, (r : ℝ) * (1 / 2 : ℝ) ^ r) = 2 := by
  have hs : Summable (fun r : ℕ => (r : ℝ) * (1 / 2 : ℝ) ^ r) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) summable_sq_mul_half_pow
    have h1 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hshift := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, pow_zero, mul_one, zero_add] at hshift
  have hexpand : (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) =
      (1 / 2 : ℝ) * (∑' r : ℕ, (r : ℝ) * (1 / 2 : ℝ) ^ r) +
      (1 / 2 : ℝ) * (∑' r : ℕ, (1 / 2 : ℝ) ^ r) := by
    have hfun : (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) =
        fun r : ℕ => (1 / 2 : ℝ) * ((r : ℝ) * (1 / 2 : ℝ) ^ r) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
      ext r; push_cast; rw [pow_succ]; ring
    rw [hfun, Summable.tsum_add (hs.mul_left _) (summable_geometric_two.mul_left _),
        tsum_mul_left, tsum_mul_left]
  rw [tsum_geometric_two] at hexpand
  linarith

/-- Closed-form tail sum `∑' r : ℕ, (r + m + 1) * (1 / 2)^(r + m + 1) = (m + 2) * (1 / 2)^m`. -/
lemma tsum_shifted_linear_half_pow (m : ℕ) :
    (∑' r : ℕ, ((r + m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + m + 1)) =
      ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
  have hs_lin : Summable (fun r : ℕ => (r : ℝ) * (1 / 2 : ℝ) ^ r) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) summable_sq_mul_half_pow
    have h1 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hfun : (fun r : ℕ => ((r + m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + m + 1)) =
      fun r : ℕ => (1 / 2 : ℝ) ^ (m + 1) * ((r : ℝ) * (1 / 2 : ℝ) ^ r) +
        ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ r := by
    ext r
    have hpow : (1 / 2 : ℝ) ^ (r + m + 1) = (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ r := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    push_cast
    ring
  rw [hfun, Summable.tsum_add (hs_lin.mul_left _) (summable_geometric_two.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_nat_mul_half_pow, tsum_geometric_two, pow_succ]
  ring

/-- Uniform bound `|A_c c y| ≤ K_bound S m` for `S ≥ 1`, `m ≥ 64(S + 1)²`, `c ∈ CodeCube`, `|y| ≤ S`. -/
theorem abs_A_c_le_K_bound {S : ℝ} (hS : 1 ≤ S) {m : ℕ}
    (hm : 64 * (S + 1) ^ 2 ≤ (m : ℝ)) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {y : ℝ} (hy : |y| ≤ S) :
    |A_c c y| ≤ K_bound S m := by
  have hS0 : 0 ≤ S := by linarith
  have hs := summable_weightD_mul_pow c (abs_le_one_of_mem_codeCube hc) y
  have hs_abs : Summable (fun j : ℕ => |weightD j * c j * y ^ j|) := by
    simpa [Real.norm_eq_abs] using hs.norm
  have hle1 : |A_c c y| ≤ ∑' j : ℕ, |weightD j * c j * y ^ j| := by
    simpa [A_c, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
  rw [← hs_abs.sum_add_tsum_nat_add (m + 1)] at hle1
  have hhead :
      ∑ j ∈ Finset.range (m + 1), |weightD j * c j * y ^ j| ≤
        ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (weightD_pos j), abs_pow]
    have hcj : |c j| ≤ 1 := abs_le_one_of_mem_codeCube hc j
    have hyj : |y| ^ j ≤ S ^ j := pow_le_pow_left₀ (abs_nonneg y) hy j
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have h1 : weightD j * |c j| * |y| ^ j ≤ weightD j * S ^ j := by
      have hw : 0 ≤ weightD j := le_of_lt (weightD_pos j)
      calc weightD j * |c j| * |y| ^ j
          ≤ weightD j * 1 * S ^ j :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcj hw) hyj (pow_nonneg (abs_nonneg y) j) (by positivity)
        _ = weightD j * S ^ j := by ring
    nlinarith [mul_nonneg (le_of_lt (weightD_pos j)) (pow_nonneg hS0 j)]
  have htail :
      (∑' j : ℕ, |weightD (j + (m + 1)) * c (j + (m + 1)) * y ^ (j + (m + 1))|) ≤
        ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1) := by
    have hs_shift : Summable (fun j : ℕ =>
        |weightD (j + (m + 1)) * c (j + (m + 1)) * y ^ (j + (m + 1))|) :=
      hs_abs.comp_injective (add_left_injective (m + 1))
    refine Summable.tsum_le_tsum (fun j => ?_) hs_shift (summable_K_bound_tail m)
    rw [abs_mul, abs_mul, abs_of_pos (weightD_pos _), abs_pow]
    have hcj : |c (j + (m + 1))| ≤ 1 := abs_le_one_of_mem_codeCube hc _
    have hyj : |y| ^ (j + (m + 1)) ≤ S ^ (j + (m + 1)) := pow_le_pow_left₀ (abs_nonneg y) hy _
    have hwd : weightD (j + (m + 1)) * S ^ (j + (m + 1)) ≤ (1 / 2 : ℝ) ^ (j + (m + 1)) :=
      weightD_mul_pow_le hS0 hm (by omega)
    have h1 : weightD (j + (m + 1)) * |c (j + (m + 1))| * |y| ^ (j + (m + 1)) ≤
        (1 / 2 : ℝ) ^ (j + m + 1) := by
      have hexp : j + (m + 1) = j + m + 1 := by omega
      have hw : 0 ≤ weightD (j + (m + 1)) := le_of_lt (weightD_pos _)
      calc weightD (j + (m + 1)) * |c (j + (m + 1))| * |y| ^ (j + (m + 1))
          ≤ weightD (j + (m + 1)) * 1 * S ^ (j + (m + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcj hw) hyj (pow_nonneg (abs_nonneg y) _) (by positivity)
        _ = weightD (j + (m + 1)) * S ^ (j + (m + 1)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (j + (m + 1)) := hwd
        _ = (1 / 2 : ℝ) ^ (j + m + 1) := by rw [hexp]
    have hj1 : (1 : ℝ) ≤ ((j + m + 2 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j + m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + m + 2 by omega)
      nlinarith
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j + m + 1)]
  unfold K_bound
  linarith

/-- Uniform bound `|A_c_deriv c y| ≤ K_bound S m` for `S ≥ 1`, `m ≥ 64(S + 1)²`, `c ∈ CodeCube`, `|y| ≤ S`. -/
theorem abs_A_c_deriv_le_K_bound {S : ℝ} (hS : 1 ≤ S) {m : ℕ}
    (hm : 64 * (S + 1) ^ 2 ≤ (m : ℝ)) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {y : ℝ} (hy : |y| ≤ S) :
    |A_c_deriv c y| ≤ K_bound S m := by
  have hS0 : 0 ≤ S := by linarith
  have hs := summable_A_c_deriv hc y
  have hs_abs : Summable (fun j : ℕ => |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * y ^ j|) := by
    simpa [Real.norm_eq_abs] using hs.norm
  have hle1 : |A_c_deriv c y| ≤
      ∑' j : ℕ, |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * y ^ j| := by
    simpa [A_c_deriv, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
  rw [← hs_abs.sum_add_tsum_nat_add m] at hle1
  have hhead :
      ∑ j ∈ Finset.range m, |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * y ^ j| ≤
        ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j := by
    have hshift :
        ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j =
          (∑ j ∈ Finset.range m, (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1)) +
          ((0 + 1 : ℕ) : ℝ) ^ 2 * weightD 0 * S ^ 0 :=
      Finset.sum_range_succ' _ m
    rw [hshift]
    have h0_nn : 0 ≤ ((0 + 1 : ℕ) : ℝ) ^ 2 * weightD 0 * S ^ 0 := by
      have := weightD_pos 0; positivity
    have hsum :
        ∑ j ∈ Finset.range m, |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * y ^ j| ≤
          ∑ j ∈ Finset.range m, (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (weightD_pos _), abs_pow]
      have hcj : |c (j + 1)| ≤ 1 := abs_le_one_of_mem_codeCube hc (j + 1)
      have hyj : |y| ^ j ≤ S ^ (j + 1) :=
        le_trans (pow_le_pow_left₀ (abs_nonneg y) hy j) (pow_le_pow_right₀ hS (Nat.le_succ j))
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (((j + 1) + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have h1 : ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c (j + 1)| * |y| ^ j ≤
          ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * S ^ (j + 1) := by
        have hw : 0 ≤ ((j + 1 : ℕ) : ℝ) * weightD (j + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (weightD_pos _))
        calc ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c (j + 1)| * |y| ^ j
            ≤ ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * 1 * S ^ (j + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcj hw) hyj (pow_nonneg (abs_nonneg y) j) (by positivity)
          _ = ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * S ^ (j + 1) := by ring
      have h2 : ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * S ^ (j + 1) ≤
          (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1) := by
        have hws : 0 ≤ weightD (j + 1) * S ^ (j + 1) :=
          mul_nonneg (le_of_lt (weightD_pos _)) (pow_nonneg hS0 _)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hj_le hws
      exact le_trans h1 h2
    linarith
  have htail :
      (∑' j : ℕ, |((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) * c (j + m + 1) * y ^ (j + m)|) ≤
        ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1) := by
    have hs_shift : Summable (fun j : ℕ =>
        |((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) * c (j + m + 1) * y ^ (j + m)|) :=
      hs_abs.comp_injective (add_left_injective m)
    refine Summable.tsum_le_tsum (fun j => ?_) hs_shift (summable_K_bound_tail m)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (weightD_pos _), abs_pow]
    have hcj : |c (j + m + 1)| ≤ 1 := abs_le_one_of_mem_codeCube hc _
    have hyj : |y| ^ (j + m) ≤ S ^ (j + m + 1) :=
      le_trans (pow_le_pow_left₀ (abs_nonneg y) hy _) (pow_le_pow_right₀ hS (Nat.le_succ _))
    have hwd : weightD (j + m + 1) * S ^ (j + m + 1) ≤ (1 / 2 : ℝ) ^ (j + m + 1) :=
      weightD_mul_pow_le hS0 hm (by omega)
    have hj_le : ((j + m + 1 : ℕ) : ℝ) ≤ ((j + m + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hw : 0 ≤ ((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (weightD_pos _))
    calc ((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) * |c (j + m + 1)| * |y| ^ (j + m)
        ≤ ((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) * 1 * S ^ (j + m + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcj hw) hyj (pow_nonneg (abs_nonneg y) _) (by positivity)
      _ = ((j + m + 1 : ℕ) : ℝ) * (weightD (j + m + 1) * S ^ (j + m + 1)) := by ring
      _ ≤ ((j + m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1) :=
          mul_le_mul_of_nonneg_left hwd (Nat.cast_nonneg _)
      _ ≤ ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1) :=
          mul_le_mul_of_nonneg_right hj_le (by positivity)
  unfold K_bound
  linarith

/-- Section 2.3 rectangle perturbation bound for `A_c`:
if `c ∈ CodeCube` lies in rectangle `r`, then on `|y| ≤ S`,
`|A_c c y - A_c (repCode m l r) y| ≤ 2 * (m + 2) * (1 / 2)^m + K_bound S m * 2^(1 - l)`. -/
theorem abs_A_c_sub_le_of_inRect {S : ℝ} (hS : 1 ≤ S) {m l : ℕ}
    (hm : 64 * (S + 1) ^ 2 ≤ (m : ℝ)) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx m l} (hr : inRect m l c r) {y : ℝ} (hy : |y| ≤ S) :
    |A_c c y - A_c (repCode m l r) y| ≤
      2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + K_bound S m * (2 : ℝ) ^ (1 - (l : ℤ)) := by
  have hS0 : 0 ≤ S := by linarith
  set c' : ℕ → ℝ := repCode m l r
  have hc' : c' ∈ CodeCube := repCode_mem_codeCube m l r
  have hs1 := summable_weightD_mul_pow c (abs_le_one_of_mem_codeCube hc) y
  have hs2 := summable_weightD_mul_pow c' (abs_le_one_of_mem_codeCube hc') y
  have hsub_eq : A_c c y - A_c c' y = ∑' j : ℕ, weightD j * (c j - c' j) * y ^ j := by
    unfold A_c
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr (fun j => by ring)
  have hs_diff : Summable (fun j : ℕ => weightD j * (c j - c' j) * y ^ j) := by
    refine (hs1.sub hs2).congr (fun j => by ring)
  have hs_abs : Summable (fun j : ℕ => |weightD j * (c j - c' j) * y ^ j|) := by
    simpa [Real.norm_eq_abs] using hs_diff.norm
  have hle1 : |A_c c y - A_c c' y| ≤ ∑' j : ℕ, |weightD j * (c j - c' j) * y ^ j| := by
    rw [hsub_eq]
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
  rw [← hs_abs.sum_add_tsum_nat_add (m + 1)] at hle1
  have hhead :
      ∑ j ∈ Finset.range (m + 1), |weightD j * (c j - c' j) * y ^ j| ≤
        K_bound S m * (2 : ℝ) ^ (1 - (l : ℤ)) := by
    have h2l : (2 : ℝ) ^ (-(l : ℤ)) ≤ (2 : ℝ) ^ (1 - (l : ℤ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
      have heq : (2 : ℝ) ^ (1 - (l : ℤ)) = 2 * (2 : ℝ) ^ (-(l : ℤ)) := by
        rw [show (1 : ℤ) - (l : ℤ) = 1 + -(l : ℤ) by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith
    have hsum :
        ∑ j ∈ Finset.range (m + 1), |weightD j * (c j - c' j) * y ^ j| ≤
          (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) *
            (2 : ℝ) ^ (1 - (l : ℤ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjlt : j < m + 1 := Finset.mem_range.mp hj
      rw [abs_mul, abs_mul, abs_of_pos (weightD_pos j), abs_pow]
      have hcj : |c j - c' j| ≤ (2 : ℝ) ^ (1 - (l : ℤ)) :=
        le_trans (hr ⟨j, hjlt⟩) h2l
      have hyj : |y| ^ j ≤ S ^ j := pow_le_pow_left₀ (abs_nonneg y) hy j
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      have hws : 0 ≤ weightD j * S ^ j := mul_nonneg (le_of_lt (weightD_pos j)) (pow_nonneg hS0 j)
      calc weightD j * |c j - c' j| * |y| ^ j
          = (weightD j * |y| ^ j) * |c j - c' j| := by ring
        _ ≤ (weightD j * S ^ j) * (2 : ℝ) ^ (1 - (l : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hyj (le_of_lt (weightD_pos j))) hcj
              (abs_nonneg _) hws
        _ ≤ (((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j) * (2 : ℝ) ^ (1 - (l : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
    have hK_ge : ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j ≤
        K_bound S m := by
      unfold K_bound
      have ht_nn : 0 ≤ ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1) :=
        tsum_nonneg (fun _ => by positivity)
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right hK_ge (by positivity))
  have htail :
      (∑' j : ℕ, |weightD (j + (m + 1)) * (c (j + (m + 1)) - c' (j + (m + 1))) *
          y ^ (j + (m + 1))|) ≤ 2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    have hgeom_shift : Summable (fun j : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ (j + (m + 1))) :=
      ((summable_nat_add_iff (m + 1)).mpr summable_geometric_two).mul_left 2
    have h1 :
        (∑' j : ℕ, |weightD (j + (m + 1)) * (c (j + (m + 1)) - c' (j + (m + 1))) *
            y ^ (j + (m + 1))|) ≤
          ∑' j : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ (j + (m + 1)) := by
      have hs_shift : Summable (fun j : ℕ =>
          |weightD (j + (m + 1)) * (c (j + (m + 1)) - c' (j + (m + 1))) * y ^ (j + (m + 1))|) :=
        hs_abs.comp_injective (add_left_injective (m + 1))
      refine Summable.tsum_le_tsum (fun j => ?_) hs_shift hgeom_shift
      rw [abs_mul, abs_mul, abs_of_pos (weightD_pos _), abs_pow]
      have hcdiff : |c (j + (m + 1)) - c' (j + (m + 1))| ≤ 2 := by
        have h1 := abs_le_one_of_mem_codeCube hc (j + (m + 1))
        have h2 := abs_le_one_of_mem_codeCube hc' (j + (m + 1))
        have htri := abs_sub (c (j + (m + 1))) (c' (j + (m + 1)))
        linarith
      have hyj : |y| ^ (j + (m + 1)) ≤ S ^ (j + (m + 1)) := pow_le_pow_left₀ (abs_nonneg y) hy _
      have hwd : weightD (j + (m + 1)) * S ^ (j + (m + 1)) ≤ (1 / 2 : ℝ) ^ (j + (m + 1)) :=
        weightD_mul_pow_le hS0 hm (by omega)
      calc weightD (j + (m + 1)) * |c (j + (m + 1)) - c' (j + (m + 1))| * |y| ^ (j + (m + 1))
          = |c (j + (m + 1)) - c' (j + (m + 1))| * (weightD (j + (m + 1)) * |y| ^ (j + (m + 1))) := by ring
        _ ≤ 2 * (weightD (j + (m + 1)) * S ^ (j + (m + 1))) :=
            mul_le_mul hcdiff (mul_le_mul_of_nonneg_left hyj (le_of_lt (weightD_pos _)))
              (mul_nonneg (le_of_lt (weightD_pos _)) (pow_nonneg (abs_nonneg y) _)) (by norm_num)
        _ ≤ 2 * (1 / 2 : ℝ) ^ (j + (m + 1)) :=
            mul_le_mul_of_nonneg_left hwd (by norm_num)
    have h2 : (∑' j : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ (j + (m + 1))) = 2 * (1 / 2 : ℝ) ^ m := by
      have hfun : (fun j : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ (j + (m + 1))) =
          fun j => (2 * (1 / 2 : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ j := by
        ext j; rw [pow_add]; ring
      rw [hfun, tsum_mul_left, tsum_geometric_two, pow_succ]
      ring
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  linarith

/-- Section 2.3 rectangle perturbation bound for `A_c_deriv`:
if `c ∈ CodeCube` lies in rectangle `r`, then on `|y| ≤ S`,
`|A_c_deriv c y - A_c_deriv (repCode m l r) y| ≤ 2 * (m + 2) * (1 / 2)^m + K_bound S m * 2^(1 - l)`. -/
theorem abs_A_c_deriv_sub_le_of_inRect {S : ℝ} (hS : 1 ≤ S) {m l : ℕ}
    (hm : 64 * (S + 1) ^ 2 ≤ (m : ℝ)) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx m l} (hr : inRect m l c r) {y : ℝ} (hy : |y| ≤ S) :
    |A_c_deriv c y - A_c_deriv (repCode m l r) y| ≤
      2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + K_bound S m * (2 : ℝ) ^ (1 - (l : ℤ)) := by
  have hS0 : 0 ≤ S := by linarith
  set c' : ℕ → ℝ := repCode m l r
  have hc' : c' ∈ CodeCube := repCode_mem_codeCube m l r
  have hs1 := summable_A_c_deriv hc y
  have hs2 := summable_A_c_deriv hc' y
  have hsub_eq : A_c_deriv c y - A_c_deriv c' y =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * (c (j + 1) - c' (j + 1)) * y ^ j := by
    unfold A_c_deriv
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr (fun j => by ring)
  have hs_diff : Summable (fun j : ℕ =>
      ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * (c (j + 1) - c' (j + 1)) * y ^ j) := by
    refine (hs1.sub hs2).congr (fun j => by ring)
  have hs_abs : Summable (fun j : ℕ =>
      |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * (c (j + 1) - c' (j + 1)) * y ^ j|) := by
    simpa [Real.norm_eq_abs] using hs_diff.norm
  have hle1 : |A_c_deriv c y - A_c_deriv c' y| ≤
      ∑' j : ℕ, |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * (c (j + 1) - c' (j + 1)) * y ^ j| := by
    rw [hsub_eq]
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
  rw [← hs_abs.sum_add_tsum_nat_add m] at hle1
  have hhead :
      ∑ j ∈ Finset.range m,
          |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * (c (j + 1) - c' (j + 1)) * y ^ j| ≤
        K_bound S m * (2 : ℝ) ^ (1 - (l : ℤ)) := by
    have h2l : (2 : ℝ) ^ (-(l : ℤ)) ≤ (2 : ℝ) ^ (1 - (l : ℤ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
      have heq : (2 : ℝ) ^ (1 - (l : ℤ)) = 2 * (2 : ℝ) ^ (-(l : ℤ)) := by
        rw [show (1 : ℤ) - (l : ℤ) = 1 + -(l : ℤ) by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith
    have hsum :
        ∑ j ∈ Finset.range m,
            |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * (c (j + 1) - c' (j + 1)) * y ^ j| ≤
          (∑ j ∈ Finset.range m, (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1)) *
            (2 : ℝ) ^ (1 - (l : ℤ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjlt : j + 1 < m + 1 := by have := Finset.mem_range.mp hj; omega
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (weightD_pos _), abs_pow]
      have hcj : |c (j + 1) - c' (j + 1)| ≤ (2 : ℝ) ^ (1 - (l : ℤ)) :=
        le_trans (hr ⟨j + 1, hjlt⟩) h2l
      have hyj : |y| ^ j ≤ S ^ (j + 1) :=
        le_trans (pow_le_pow_left₀ (abs_nonneg y) hy j) (pow_le_pow_right₀ hS (Nat.le_succ j))
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (((j + 1) + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hws : 0 ≤ ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * S ^ (j + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (weightD_pos _))) (pow_nonneg hS0 _)
      calc ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c (j + 1) - c' (j + 1)| * |y| ^ j
          = (((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |y| ^ j) * |c (j + 1) - c' (j + 1)| := by ring
        _ ≤ (((j + 1 : ℕ) : ℝ) * weightD (j + 1) * S ^ (j + 1)) * (2 : ℝ) ^ (1 - (l : ℤ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hyj (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (weightD_pos _))))
              hcj (abs_nonneg _) hws
        _ ≤ ((((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1)) *
              (2 : ℝ) ^ (1 - (l : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right hj_le
              (mul_nonneg (le_of_lt (weightD_pos _)) (pow_nonneg hS0 _))
    have hK_ge :
        ∑ j ∈ Finset.range m, (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1) ≤
          K_bound S m := by
      unfold K_bound
      have hshift :
          ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j =
            (∑ j ∈ Finset.range m, (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1)) +
            ((0 + 1 : ℕ) : ℝ) ^ 2 * weightD 0 * S ^ 0 :=
        Finset.sum_range_succ' _ m
      have h0_nn : 0 ≤ ((0 + 1 : ℕ) : ℝ) ^ 2 * weightD 0 * S ^ 0 := by
        have := weightD_pos 0; positivity
      have ht_nn : 0 ≤ ∑' j : ℕ, ((j + m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (j + m + 1) :=
        tsum_nonneg (fun _ => by positivity)
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right hK_ge (by positivity))
  have htail :
      (∑' j : ℕ, |((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) *
          (c (j + m + 1) - c' (j + m + 1)) * y ^ (j + m)|) ≤
        2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    have hlin_summ : Summable (fun j : ℕ =>
        (2 : ℝ) * (((j + m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
        ((summable_K_bound_tail m).mul_left 2)
      have h1 : ((j + m + 1 : ℕ) : ℝ) ≤ ((j + m + 2 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
    have h1 :
        (∑' j : ℕ, |((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) *
            (c (j + m + 1) - c' (j + m + 1)) * y ^ (j + m)|) ≤
          ∑' j : ℕ, (2 : ℝ) * (((j + m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1)) := by
      have hs_shift : Summable (fun j : ℕ =>
          |((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) *
            (c (j + m + 1) - c' (j + m + 1)) * y ^ (j + m)|) :=
        hs_abs.comp_injective (add_left_injective m)
      refine Summable.tsum_le_tsum (fun j => ?_) hs_shift hlin_summ
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (weightD_pos _), abs_pow]
      have hcdiff : |c (j + m + 1) - c' (j + m + 1)| ≤ 2 := by
        have h1 := abs_le_one_of_mem_codeCube hc (j + m + 1)
        have h2 := abs_le_one_of_mem_codeCube hc' (j + m + 1)
        have htri := abs_sub (c (j + m + 1)) (c' (j + m + 1))
        linarith
      have hyj : |y| ^ (j + m) ≤ S ^ (j + m + 1) :=
        le_trans (pow_le_pow_left₀ (abs_nonneg y) hy _) (pow_le_pow_right₀ hS (Nat.le_succ _))
      have hwd : weightD (j + m + 1) * S ^ (j + m + 1) ≤ (1 / 2 : ℝ) ^ (j + m + 1) :=
        weightD_mul_pow_le hS0 hm (by omega)
      calc ((j + m + 1 : ℕ) : ℝ) * weightD (j + m + 1) * |c (j + m + 1) - c' (j + m + 1)| *
              |y| ^ (j + m)
          = |c (j + m + 1) - c' (j + m + 1)| *
              (((j + m + 1 : ℕ) : ℝ) * (weightD (j + m + 1) * |y| ^ (j + m))) := by ring
        _ ≤ 2 * (((j + m + 1 : ℕ) : ℝ) * (weightD (j + m + 1) * S ^ (j + m + 1))) :=
            mul_le_mul hcdiff
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hyj (le_of_lt (weightD_pos _))) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (le_of_lt (weightD_pos _)) (pow_nonneg (abs_nonneg y) _)))
              (by norm_num)
        _ ≤ 2 * (((j + m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hwd (Nat.cast_nonneg _)) (by norm_num)
    rw [tsum_mul_left, tsum_shifted_linear_half_pow m] at h1
    linarith
  linarith

/-- Uniform decoder perturbation bound on `|y| ≤ S` for codes in a dyadic rectangle `r`
(in terms of the explicit stage error `stageC * δ`). -/
lemma abs_g_c_sub_le_stage_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {y : ℝ} (hy : |y| ≤ (stageS k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |g_c B H c y - g_c B H (repCode m l r) y| ≤
      stageC k σ p * (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m +
        stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ))) := by
  intro B H m l
  set S : ℝ := (stageS k σ p : ℝ)
  set K : ℝ := stageK k σ p
  set b0 : ℝ := stageB0 k σ p
  set δ : ℝ := 2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + K * (2 : ℝ) ^ (1 - (l : ℤ))
  have hS1 : (1 : ℝ) ≤ S := by dsimp only [S]; exact_mod_cast stageS_ge_one k σ p
  have hS0 : 0 ≤ S := by linarith
  have hm := stageM_ge k σ p
  have hA := abs_A_c_sub_le_of_inRect hS1 hm hc hr hy
  have hA' := abs_A_c_deriv_sub_le_of_inRect hS1 hm hc hr hy
  have hK_bound : |A_c_deriv c y| ≤ K := abs_A_c_deriv_le_K_bound hS1 hm hc hy
  have hby_pos : 0 < denomFloor H y := Real.exp_pos _
  have hb0_pos : 0 < b0 := stageB0_pos k σ p
  have hb0_le : b0 ≤ denomFloor H y := denomFloor_ge_of_abs_le (HParam_nonneg σ) hS0 hy
  have hK_nn : 0 ≤ K := by linarith [stageK_ge_one k σ p]
  have hL_nn : 0 ≤ linearEnvelope B y := by
    unfold linearEnvelope
    linarith [abs_nonneg y, BParam_nonneg σ]
  have hdiv := clipped_div_diff_le hby_pos hK_nn hL_nn hA hA' hK_bound
  have hinv_le : (denomFloor H y)⁻¹ ≤ b0⁻¹ :=
    inv_anti₀ hb0_pos hb0_le
  have hC_le : (denomFloor H y)⁻¹ + K * (denomFloor H y)⁻¹ ^ 2 ≤ stageC k σ p := by
    unfold stageC
    have hsq_le : (denomFloor H y)⁻¹ ^ 2 ≤ b0⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_le 2
    nlinarith
  have hδ_nn : 0 ≤ δ := by positivity
  unfold g_c clippedDecoder
  exact le_trans hdiv (mul_le_mul_of_nonneg_right hC_le hδ_nn)

/-- Section 2.3 decoder replacement error `< η / (2 W)`:
for `c ∈ CodeCube`, `inRect m l c r`, and `|y| ≤ S`,
`|g_c B H c y - g_c B H (repCode m l r) y| < stageEta p / (2 * W)`. -/
theorem abs_g_c_sub_lt_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {y : ℝ} (hy : |y| ≤ (stageS k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let W := (stageW k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |g_c B H c y - g_c B H (repCode m l r) y| < stageEta p / (2 * W) := by
  intro B H W m l
  have hW_pos : 0 < W := Nat.cast_pos.mpr (stageW_pos k σ p)
  have hle := abs_g_c_sub_le_stage_of_inRect k σ p hc hr hy
  have hlt := stageM_L_err_lt_eta k σ p
  have hdiv : stageC k σ p *
      (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ))) <
      stageEta p / (2 * W) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * W)]
    linarith
  exact lt_of_le_of_lt hle hdiv

/-- Uniform truncated risk replacement bound in terms of the explicit stage error `2 * W * stageC * δ`. -/
lemma abs_R_trunc_sub_le_stage_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {t : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let W := (stageW k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |R_trunc B H R c t - R_trunc B H R (repCode m l r) t| ≤
      2 * W * stageC k σ p *
        (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ))) := by
  intro B H R W m l
  set c' : ℕ → ℝ := repCode m l r
  have hc' : c' ∈ CodeCube := repCode_mem_codeCube m l r
  have hB : 0 ≤ B := BParam_nonneg σ
  set T : ℝ := (stageT k σ p : ℝ)
  set S : ℝ := (stageS k σ p : ℝ)
  set ε : ℝ := 2 * W * stageC k σ p *
    (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ)))
  have hε_nn : 0 ≤ ε := by
    have hK_nn : 0 ≤ stageK k σ p := by linarith [stageK_ge_one k σ p]
    have hC_nn : 0 ≤ stageC k σ p := by
      unfold stageC
      have := stageB0_pos k σ p
      positivity
    positivity
  unfold R_trunc
  rw [← integral_sub (integrable_risk_integrand hB H hc t).integrableOn
        (integrable_risk_integrand hB H hc' t).integrableOn]
  have hpt : ∀ v ∈ Set.Icc (-R) R,
      ‖(t - g_c B H c (t + v)) ^ 2 - (t - g_c B H c' (t + v)) ^ 2‖ ≤ ε := by
    intro v hv
    rw [Real.norm_eq_abs]
    have hv_abs : |v| ≤ R := abs_le.mpr hv
    have hyv : |t + v| ≤ S := by
      have hS_eq : S = T + R := by dsimp only [S, T, R, stageS]; push_cast; ring
      have htri := abs_add_le t v
      linarith
    have hW_ge : 3 * T + 2 * R + B ≤ W := by
      have hW_eq : W = 3 * T + 2 * R + B + 1 := by
        dsimp only [W, T, R, B, stageW]; push_cast; ring
      linarith
    have hres1 : |t - g_c B H c (t + v)| ≤ W := by
      have hg1 : |g_c B H c (t + v)| ≤ 2 * |t + v| + B := abs_clippedDecoder_le hB H _ _ _
      have htri1 := abs_sub t (g_c B H c (t + v))
      have htri2 := abs_add_le t v
      linarith
    have hres2 : |t - g_c B H c' (t + v)| ≤ W := by
      have hg2 : |g_c B H c' (t + v)| ≤ 2 * |t + v| + B := abs_clippedDecoder_le hB H _ _ _
      have htri1 := abs_sub t (g_c B H c' (t + v))
      have htri2 := abs_add_le t v
      linarith
    have hsum_le : |(t - g_c B H c (t + v)) + (t - g_c B H c' (t + v))| ≤ 2 * W := by
      have htri := abs_add_le (t - g_c B H c (t + v)) (t - g_c B H c' (t + v))
      linarith
    have hfact :
        (t - g_c B H c (t + v)) ^ 2 - (t - g_c B H c' (t + v)) ^ 2 =
          ((t - g_c B H c (t + v)) + (t - g_c B H c' (t + v))) *
            (g_c B H c' (t + v) - g_c B H c (t + v)) := by ring
    rw [hfact, abs_mul, abs_sub_comm]
    have hgdiff := abs_g_c_sub_le_stage_of_inRect k σ p hc hr hyv
    calc |(t - g_c B H c (t + v)) + (t - g_c B H c' (t + v))| *
            |g_c B H c (t + v) - g_c B H c' (t + v)|
        ≤ (2 * W) * (stageC k σ p *
            (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m +
              stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ)))) :=
          mul_le_mul hsum_le hgdiff (abs_nonneg _) (by positivity)
      _ = ε := by dsimp only [ε]; ring
  have hnorm := norm_setIntegral_le_of_norm_le_const (measure_lt_top stdGauss _) hpt
  rw [Real.norm_eq_abs, Measure.real] at hnorm
  have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
    have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  nlinarith

/-- Section 2.3 truncated risk replacement error `< η`:
for `c ∈ CodeCube`, `inRect m l c r`, and `|t| ≤ T`,
`|R_trunc B H R c t - R_trunc B H R (repCode m l r) t| < stageEta p`. -/
theorem abs_R_trunc_sub_lt_of_inRect (k σ : ℝ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r)
    {t : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |R_trunc B H R c t - R_trunc B H R (repCode m l r) t| < stageEta p :=
  lt_of_le_of_lt (abs_R_trunc_sub_le_stage_of_inRect k σ p hc hr ht) (stageM_L_err_lt_eta k σ p)

/-- Section 2.3 truncated value replacement error `< η`:
for `k > 0, σ > 0, c ∈ CodeCube`, `inRect m l c r`,
`|M_trunc k σ B H R T c - M_trunc k σ B H R T (repCode m l r)| < stageEta p`. -/
theorem abs_M_trunc_sub_lt_of_inRect {k σ : ℝ} (hk : 0 < k) (_hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r) :
    let B := (BParam σ : ℝ)
    let H := (HParam σ : ℝ)
    let R := (stageR k σ p : ℝ)
    let T := (stageT k σ p : ℝ)
    let m := stageM k σ p
    let l := stageL k σ p
    |M_trunc k σ B H R T c - M_trunc k σ B H R T (repCode m l r)| < stageEta p := by
  intro B H R T m l
  set c' : ℕ → ℝ := repCode m l r
  have hc' : c' ∈ CodeCube := repCode_mem_codeCube m l r
  have hB : 0 ≤ B := BParam_nonneg σ
  have hT : 0 ≤ T := Nat.cast_nonneg _
  set ε : ℝ := 2 * (stageW k σ p : ℝ) * stageC k σ p *
    (2 * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m + stageK k σ p * (2 : ℝ) ^ (1 - (l : ℤ)))
  have hε_nn : 0 ≤ ε := by
    have hK_nn : 0 ≤ stageK k σ p := by linarith [stageK_ge_one k σ p]
    have hC_nn : 0 ≤ stageC k σ p := by
      unfold stageC
      have := stageB0_pos k σ p
      positivity
    positivity
  have hpt : ∀ x : ℝ, |m_trunc k B H R T c x - m_trunc k B H R T c' x| ≤ ε := by
    intro x
    unfold m_trunc
    have hKne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
    have hQ1_bdd : BddBelow ((Q_trunc k B H R c x) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) B H R c x t⟩
    have hQ2_bdd : BddBelow ((Q_trunc k B H R c' x) '' Set.Icc (-T) T) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) B H R c' x t⟩
    have h1 : sInf ((Q_trunc k B H R c x) '' Set.Icc (-T) T) ≤
        sInf ((Q_trunc k B H R c' x) '' Set.Icc (-T) T) + ε := by
      refine sInf_image_le_sInf_image_add hKne hQ1_bdd (fun t ht => ?_)
      have hRdiff := (abs_le.mp (abs_R_trunc_sub_le_stage_of_inRect k σ p hc hr (abs_le.mpr ht))).2
      unfold Q_trunc
      linarith
    have h2 : sInf ((Q_trunc k B H R c' x) '' Set.Icc (-T) T) ≤
        sInf ((Q_trunc k B H R c x) '' Set.Icc (-T) T) + ε := by
      refine sInf_image_le_sInf_image_add hKne hQ2_bdd (fun t ht => ?_)
      have hRdiff := (abs_le.mp (abs_R_trunc_sub_le_stage_of_inRect k σ p hc hr (abs_le.mpr ht))).1
      unfold Q_trunc
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hint1 : IntegrableOn (fun u : ℝ => m_trunc k B H R T c (σ * u)) (Set.Icc (-R) R) stdGauss :=
    ((continuous_m_trunc_in_x hB hT k H R hc).comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun u : ℝ => m_trunc k B H R T c' (σ * u)) (Set.Icc (-R) R) stdGauss :=
    ((continuous_m_trunc_in_x hB hT k H R hc').comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  unfold M_trunc
  rw [← integral_sub hint1 hint2]
  have hnorm := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (-R) R)
    (measure_lt_top stdGauss (Set.Icc (-R) R))
    (f := fun u : ℝ => m_trunc k B H R T c (σ * u) - m_trunc k B H R T c' (σ * u))
    (C := ε) (fun u _ => by rw [Real.norm_eq_abs]; exact hpt (σ * u))
  rw [Real.norm_eq_abs, Measure.real] at hnorm
  have hprob_le : (stdGauss (Set.Icc (-R) R)).toReal ≤ 1 := by
    have hle : stdGauss (Set.Icc (-R) R) ≤ stdGauss Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hlt := stageM_L_err_lt_eta k σ p
  nlinarith

end Witsenhausen
