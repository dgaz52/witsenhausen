module

public import Witsenhausen.LeastAction
public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.PosteriorGaussian
public import Witsenhausen.Compactness
public import Witsenhausen.OptimalExistence
public import Witsenhausen.FiniteTables
public import Witsenhausen.CodeDiscretization
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
# Witsenhausen's Counterexample — Section 2.4: Finite Rational Midpoint Tables,
# Piecewise-Constant Row Policies, and Section 2.4 Error Bounds

This file formalizes Chapter 2, Section 2.4 of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Lipschitz bound `G` for representative decoders on `[-S, S]`**:
   - `stageG`
   - `abs_A_c_deriv_le_stageK`, `A_c_lip_on_Icc_S`, `A_c_deriv_lip_on_Icc_S`
   - `g_rep_lip_on_Icc_S`
2. **Sup bound `P`, box Lipschitz constant `E`, and uniform midpoint grid**:
   - `stageP`, `stageE`, `stageRho`, `gridNu`, `gridNt`
   - `uCell`, `uMid`, `uCellIdx`, `tMid`
   - Partition properties (`measurableSet_uCell`, `pairwise_disjoint_uCell`, `iUnion_uCell`)
3. **Rational cell masses, rational table entries, `tableScore : ℚ`, and `rowPolicy : ℝ → ℝ`**:
   - `wRat`, `aRat`, `hRat`, `rowScore`, `bestRowIdx`, `tableScore`, `rowPolicy`
4. **The three Section 2.4 error bounds and uniform envelope**:
   - `measurable_rowPolicy`
   - `tableScore_approx_M_val`: `|(tableScore k σ p r : ℝ) - M_val ... c| ≤ 4 * stageEta p`
   - `witsCost_rowPolicy_le`: `Admissible σ (rowPolicy ...) g_rep ∧ witsCost ... ≤ tableScore + 3 * stageEta p`
   - `rowPolicy_condLoss_le`: `Q_c ... x (rowPolicy ... x) ≤ m_c ... x + 4 * stageEta p`
   - `abs_rowPolicy_le`: `|rowPolicy ... x| ≤ 2 * |x| + √((DParam σ + 4) / k)`
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Lipschitz bound `G` for representative decoders on `[-S, S]` -/

/-- Representative code `repCode m l r` vanishes for `j > m`. -/
lemma repCode_eq_zero_of_gt (m l : ℕ) (r : RectIdx m l) {j : ℕ} (hj : m < j) :
    repCode m l r j = 0 := by
  unfold repCode
  have hnot : ¬ j < m + 1 := by omega
  simp [hnot]

/-- Finite polynomial formula for `A_c (repCode m l r)`. -/
lemma A_c_repCode_eq_sum (m l : ℕ) (r : RectIdx m l) (y : ℝ) :
    A_c (repCode m l r) y =
      ∑ j ∈ Finset.range (m + 1), weightD j * repCode m l r j * y ^ j := by
  unfold A_c
  refine tsum_eq_sum (fun j hj => ?_)
  have hgt : m < j := by
    rw [Finset.mem_range] at hj
    omega
  rw [repCode_eq_zero_of_gt m l r hgt]
  ring

/-- Finite polynomial formula for `A_c_deriv (repCode m l r)`. -/
lemma A_c_deriv_repCode_eq_sum (m l : ℕ) (r : RectIdx m l) (y : ℝ) :
    A_c_deriv (repCode m l r) y =
      ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * repCode m l r (j + 1) * y ^ j := by
  unfold A_c_deriv
  refine tsum_eq_sum (fun j hj => ?_)
  have hgt : m < j + 1 := by
    rw [Finset.mem_range] at hj
    omega
  rw [repCode_eq_zero_of_gt m l r hgt]
  ring

/-- `A_c (repCode m l r)` has derivative `A_c_deriv (repCode m l r) y` at every `y : ℝ`. -/
lemma hasDerivAt_A_c_repCode (m l : ℕ) (r : RectIdx m l) (y : ℝ) :
    HasDerivAt (A_c (repCode m l r)) (A_c_deriv (repCode m l r) y) y := by
  have heq : A_c (repCode m l r) =
      fun z => (∑ j ∈ Finset.range m, weightD (j + 1) * repCode m l r (j + 1) * z ^ (j + 1)) +
        weightD 0 * repCode m l r 0 * z ^ 0 := by
    ext z
    rw [A_c_repCode_eq_sum, Finset.sum_range_succ']
  rw [heq, A_c_deriv_repCode_eq_sum]
  have hsum : HasDerivAt
      (fun z => ∑ j ∈ Finset.range m, weightD (j + 1) * repCode m l r (j + 1) * z ^ (j + 1))
      (∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * repCode m l r (j + 1) * y ^ j) y := by
    have h := HasDerivAt.fun_sum (u := Finset.range m)
      (A := fun j z => weightD (j + 1) * repCode m l r (j + 1) * z ^ (j + 1))
      (A' := fun j => weightD (j + 1) * repCode m l r (j + 1) * (((j + 1 : ℕ) : ℝ) * y ^ j))
      (fun j _ => by
        have hp : HasDerivAt (fun z : ℝ => z ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * y ^ j) y := by
          simpa using hasDerivAt_pow (j + 1) y
        exact hp.const_mul (weightD (j + 1) * repCode m l r (j + 1)))
    convert h using 1
    refine Finset.sum_congr rfl (fun j _ => by ring)
  simpa only [pow_zero, mul_one] using hsum.add_const (weightD 0 * repCode m l r 0)

/-- `A_c_deriv (repCode m l r)` has derivative equal to its termwise polynomial derivative. -/
lemma hasDerivAt_A_c_deriv_repCode (m l : ℕ) (r : RectIdx m l) (y : ℝ) :
    HasDerivAt (A_c_deriv (repCode m l r))
      (∑ j ∈ Finset.range m,
        ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * repCode m l r (j + 1) * ((j : ℝ) * y ^ (j - 1))) y := by
  have heq : A_c_deriv (repCode m l r) =
      fun z => ∑ j ∈ Finset.range m,
        ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * repCode m l r (j + 1) * z ^ j := by
    ext z
    exact A_c_deriv_repCode_eq_sum m l r z
  rw [heq]
  exact HasDerivAt.fun_sum (u := Finset.range m)
    (fun j _ => (hasDerivAt_pow j y).const_mul _)

/-- Uniform bound on the first derivative `|A_c_deriv (repCode m l r) y| ≤ stageK k σ p` on `[-S, S]`. -/
theorem abs_A_c_deriv_le_stageK (k σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    {y : ℝ} (hy : y ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ)) :
    |A_c_deriv (repCode (stageM k σ p) (stageL k σ p) r) y| ≤ stageK k σ p := by
  have hS1 : (1 : ℝ) ≤ (stageS k σ p : ℝ) := by exact_mod_cast stageS_ge_one k σ p
  exact abs_A_c_deriv_le_K_bound hS1 (stageM_ge k σ p)
    (repCode_mem_codeCube _ _ r) (abs_le.mpr hy)

/-- `A_c (repCode m l r)` is `stageK`-Lipschitz on `[-S, S]`. -/
theorem A_c_lip_on_Icc_S (k σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    ∀ y₁ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ),
      ∀ y₂ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ),
        |A_c (repCode (stageM k σ p) (stageL k σ p) r) y₁ -
          A_c (repCode (stageM k σ p) (stageL k σ p) r) y₂| ≤
            stageK k σ p * |y₁ - y₂| := by
  set S : ℝ := (stageS k σ p : ℝ)
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hdiff : ∀ y ∈ Set.Icc (-S) S, DifferentiableAt ℝ (A_c c_rep) y :=
    fun y _ => (hasDerivAt_A_c_repCode _ _ r y).differentiableAt
  have hbound : ∀ y ∈ Set.Icc (-S) S, ‖deriv (A_c c_rep) y‖ ≤ stageK k σ p := by
    intro y hy
    rw [(hasDerivAt_A_c_repCode _ _ r y).deriv, Real.norm_eq_abs]
    exact abs_A_c_deriv_le_stageK k σ p r hy
  intro y₁ hy₁ y₂ hy₂
  have hmv := (convex_Icc (-S) S).norm_image_sub_le_of_norm_deriv_le hdiff hbound hy₂ hy₁
  simpa [c_rep, Real.norm_eq_abs] using hmv

/-- `A_c_deriv (repCode m l r)` is `stageK`-Lipschitz on `[-S, S]`. -/
theorem A_c_deriv_lip_on_Icc_S (k σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    ∀ y₁ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ),
      ∀ y₂ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ),
        |A_c_deriv (repCode (stageM k σ p) (stageL k σ p) r) y₁ -
          A_c_deriv (repCode (stageM k σ p) (stageL k σ p) r) y₂| ≤
            stageK k σ p * |y₁ - y₂| := by
  set S : ℝ := (stageS k σ p : ℝ)
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hS1 : (1 : ℝ) ≤ S := by dsimp only [S]; exact_mod_cast stageS_ge_one k σ p
  have hS0 : 0 ≤ S := by linarith
  have hc_rep : c_rep ∈ CodeCube := repCode_mem_codeCube _ _ r
  have hdiff : ∀ y ∈ Set.Icc (-S) S, DifferentiableAt ℝ (A_c_deriv c_rep) y :=
    fun y _ => (hasDerivAt_A_c_deriv_repCode _ _ r y).differentiableAt
  have hbound : ∀ y ∈ Set.Icc (-S) S, ‖deriv (A_c_deriv c_rep) y‖ ≤ stageK k σ p := by
    intro y hy
    have hy_abs : |y| ≤ S := abs_le.mpr hy
    rw [(hasDerivAt_A_c_deriv_repCode _ _ r y).deriv, Real.norm_eq_abs]
    have htri :
        |∑ j ∈ Finset.range (stageM k σ p),
            ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c_rep (j + 1) * ((j : ℝ) * y ^ (j - 1))| ≤
          ∑ j ∈ Finset.range (stageM k σ p),
            |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c_rep (j + 1) * ((j : ℝ) * y ^ (j - 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum_le :
        ∑ j ∈ Finset.range (stageM k σ p),
            |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c_rep (j + 1) * ((j : ℝ) * y ^ (j - 1))| ≤
          ∑ j ∈ Finset.range (stageM k σ p),
            (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have habs_eq :
          |((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c_rep (j + 1) * ((j : ℝ) * y ^ (j - 1))| =
          ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c_rep (j + 1)| * ((j : ℝ) * |y| ^ (j - 1)) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j + 1)),
            abs_of_pos (weightD_pos (j + 1)), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
      rw [habs_eq]
      have hcj : |c_rep (j + 1)| ≤ 1 := abs_le_one_of_mem_codeCube hc_rep (j + 1)
      have hyj : |y| ^ (j - 1) ≤ S ^ (j + 1) :=
        le_trans (pow_le_pow_left₀ (abs_nonneg y) hy_abs (j - 1))
          (pow_le_pow_right₀ hS1 (by omega : j - 1 ≤ j + 1))
      have hj_le : ((j + 1 : ℕ) : ℝ) * (j : ℝ) ≤ (((j + 1) + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hw : 0 ≤ weightD (j + 1) := le_of_lt (weightD_pos _)
      have h1 : ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c_rep (j + 1)| * ((j : ℝ) * |y| ^ (j - 1)) ≤
          ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * 1 * ((j : ℝ) * S ^ (j + 1)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hcj (by positivity)
        · exact mul_le_mul_of_nonneg_left hyj (Nat.cast_nonneg _)
      calc ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c_rep (j + 1)| * ((j : ℝ) * |y| ^ (j - 1))
          ≤ ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * 1 * ((j : ℝ) * S ^ (j + 1)) := h1
        _ = (((j + 1 : ℕ) : ℝ) * (j : ℝ)) * (weightD (j + 1) * S ^ (j + 1)) := by ring
        _ ≤ (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * (weightD (j + 1) * S ^ (j + 1)) :=
            mul_le_mul_of_nonneg_right hj_le (mul_nonneg hw (pow_nonneg hS0 _))
        _ = (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1) := by ring
    have hK_ge :
        ∑ j ∈ Finset.range (stageM k σ p),
            (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1) ≤
          stageK k σ p := by
      unfold stageK K_bound
      have hshift :
          ∑ j ∈ Finset.range (stageM k σ p + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * weightD j * S ^ j =
            (∑ j ∈ Finset.range (stageM k σ p),
              (((j + 1) + 1 : ℕ) : ℝ) ^ 2 * weightD (j + 1) * S ^ (j + 1)) +
            ((0 + 1 : ℕ) : ℝ) ^ 2 * weightD 0 * S ^ 0 :=
        Finset.sum_range_succ' _ (stageM k σ p)
      have h0_nn : 0 ≤ ((0 + 1 : ℕ) : ℝ) ^ 2 * weightD 0 * S ^ 0 := by
        have := weightD_pos 0; positivity
      have ht_nn : 0 ≤ ∑' j : ℕ, ((j + stageM k σ p + 2 : ℕ) : ℝ) ^ 2 *
          (1 / 2 : ℝ) ^ (j + stageM k σ p + 1) :=
        tsum_nonneg (fun _ => by positivity)
      linarith
    linarith
  intro y₁ hy₁ y₂ hy₂
  have hmv := (convex_Icc (-S) S).norm_image_sub_le_of_norm_deriv_le hdiff hbound hy₂ hy₁
  simpa [c_rep, Real.norm_eq_abs] using hmv

/-- Section 2.4 Lipschitz constant `G = 2 + K / b₀ + K * (K + H) / b₀²` for representative decoders. -/
noncomputable def stageG (k σ : ℝ) (p : ℕ) : ℝ :=
  2 + stageK k σ p / stageB0 k σ p +
    stageK k σ p * (stageK k σ p + (HParam σ : ℝ)) / (stageB0 k σ p) ^ 2

lemma stageG_nonneg (k σ : ℝ) (p : ℕ) : 0 ≤ stageG k σ p := by
  unfold stageG
  have hK : 0 ≤ stageK k σ p := by linarith [stageK_ge_one k σ p]
  have hb0 : 0 < stageB0 k σ p := stageB0_pos k σ p
  have hH : 0 ≤ (HParam σ : ℝ) := HParam_nonneg σ
  positivity

/-- Section 2.4 Lipschitz bound for the representative decoder `g_rep` on `[-S, S]`. -/
theorem g_rep_lip_on_Icc_S (k σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    ∀ y₁ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ),
      ∀ y₂ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ),
        |g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) y₁ -
          g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) y₂| ≤
            stageG k σ p * |y₁ - y₂| := by
  unfold g_c stageG
  exact clippedDecoder_lip_bound
    (HParam_nonneg σ)
    (by linarith [stageK_ge_one k σ p])
    (stageB0_pos k σ p)
    (A_c_lip_on_Icc_S k σ p r)
    (A_c_deriv_lip_on_Icc_S k σ p r)
    (fun y hy => abs_A_c_deriv_le_stageK k σ p r hy)
    (fun y hy => denomFloor_ge_of_abs_le (HParam_nonneg σ) (Nat.cast_nonneg _) (abs_le.mpr hy))

/-! ### Section 2: Sup bound `P`, box Lipschitz constant `E`, and uniform midpoint grid -/

/-- Section 2.4 sup norm bound `P = k (T + σ R)² + W²` on the truncated box. -/
noncomputable def stageP (k σ : ℝ) (p : ℕ) : ℝ :=
  k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) ^ 2 + (stageW k σ p : ℝ) ^ 2

/-- Section 2.4 box Lipschitz constant `E = 2 k (T + σ R)(1 + σ) + 2 W (1 + 2 G)`. -/
noncomputable def stageE (k σ : ℝ) (p : ℕ) : ℝ :=
  2 * k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) * (1 + σ) +
    2 * (stageW k σ p : ℝ) * (1 + 2 * stageG k σ p)

lemma stageP_nonneg {k : ℝ} (hk : 0 ≤ k) (σ : ℝ) (p : ℕ) : 0 ≤ stageP k σ p := by
  unfold stageP
  positivity

lemma stageE_nonneg {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ) : 0 ≤ stageE k σ p := by
  unfold stageE
  have hG : 0 ≤ stageG k σ p := stageG_nonneg k σ p
  positivity

/-- Uniform mesh width target `ρ = η / (4 * (max 0 E + 1)) > 0`, satisfying `4 E ρ < η`. -/
noncomputable def stageRho (k σ : ℝ) (p : ℕ) : ℝ :=
  stageEta p / (4 * (max 0 (stageE k σ p) + 1))

lemma stageRho_pos (k σ : ℝ) (p : ℕ) : 0 < stageRho k σ p := by
  unfold stageRho
  have hη : 0 < stageEta p := stageEta_pos p
  have hden : 0 < 4 * (max 0 (stageE k σ p) + 1) := by
    have : 0 ≤ max 0 (stageE k σ p) := le_max_left _ _
    linarith
  exact div_pos hη hden

lemma four_mul_stageE_mul_stageRho_lt_eta {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ) :
    4 * stageE k σ p * stageRho k σ p < stageEta p := by
  unfold stageRho
  have hE : 0 ≤ stageE k σ p := stageE_nonneg hk hσ p
  have hmax : max 0 (stageE k σ p) = stageE k σ p := max_eq_right hE
  rw [hmax]
  have hden : 0 < 4 * (stageE k σ p + 1) := by linarith
  have hη : 0 < stageEta p := stageEta_pos p
  rw [mul_div_assoc', div_lt_iff₀ hden]
  nlinarith

/-- Number of uniform cells on `[-R, R]` (`N_u ≥ 1`, cell width `2 R / N_u ≤ ρ`). -/
noncomputable def gridNu (k σ : ℝ) (p : ℕ) : ℕ :=
  max 1 (Nat.ceil (2 * (stageR k σ p : ℝ) / stageRho k σ p))

/-- Number of uniform cells on `[-T, T]` (`N_t ≥ 1`, cell width `2 T / N_t ≤ ρ`). -/
noncomputable def gridNt (k σ : ℝ) (p : ℕ) : ℕ :=
  max 1 (Nat.ceil (2 * (stageT k σ p : ℝ) / stageRho k σ p))

lemma gridNu_pos (k σ : ℝ) (p : ℕ) : 0 < gridNu k σ p :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma gridNt_pos (k σ : ℝ) (p : ℕ) : 0 < gridNt k σ p :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma u_cellWidth_le_rho (k σ : ℝ) (p : ℕ) :
    2 * (stageR k σ p : ℝ) / (gridNu k σ p : ℝ) ≤ stageRho k σ p := by
  have hρ : 0 < stageRho k σ p := stageRho_pos k σ p
  have hN : (0 : ℝ) < (gridNu k σ p : ℝ) := Nat.cast_pos.mpr (gridNu_pos k σ p)
  have hceil : 2 * (stageR k σ p : ℝ) / stageRho k σ p ≤ (gridNu k σ p : ℝ) := by
    have h1 := Nat.le_ceil (2 * (stageR k σ p : ℝ) / stageRho k σ p)
    have h2 : (Nat.ceil (2 * (stageR k σ p : ℝ) / stageRho k σ p) : ℝ) ≤ (gridNu k σ p : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  rw [div_le_iff₀ hN]
  have hmul := (div_le_iff₀ hρ).mp hceil
  linarith

lemma t_cellWidth_le_rho (k σ : ℝ) (p : ℕ) :
    2 * (stageT k σ p : ℝ) / (gridNt k σ p : ℝ) ≤ stageRho k σ p := by
  have hρ : 0 < stageRho k σ p := stageRho_pos k σ p
  have hN : (0 : ℝ) < (gridNt k σ p : ℝ) := Nat.cast_pos.mpr (gridNt_pos k σ p)
  have hceil : 2 * (stageT k σ p : ℝ) / stageRho k σ p ≤ (gridNt k σ p : ℝ) := by
    have h1 := Nat.le_ceil (2 * (stageT k σ p : ℝ) / stageRho k σ p)
    have h2 : (Nat.ceil (2 * (stageT k σ p : ℝ) / stageRho k σ p) : ℝ) ≤ (gridNt k σ p : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  rw [div_le_iff₀ hN]
  have hmul := (div_le_iff₀ hρ).mp hceil
  linarith

/-! #### General uniform midpoint partition of `[-L, L]` into `N ≥ 1` cells -/

/-- Left endpoint of cell `i` in the uniform `N`-cell partition of `[-L, L]`. -/
noncomputable def cellLeft (L : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  -L + (i.val : ℝ) * (2 * L / (N : ℝ))

/-- Right endpoint of cell `i` in the uniform `N`-cell partition of `[-L, L]`. -/
noncomputable def cellRight (L : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  -L + ((i.val + 1 : ℕ) : ℝ) * (2 * L / (N : ℝ))

/-- Midpoint of cell `i` in the uniform `N`-cell partition of `[-L, L]`. -/
noncomputable def cellMid (L : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  -L + ((i.val : ℝ) + 1 / 2) * (2 * L / (N : ℝ))

/-- Cell `i` in the uniform `N`-cell partition of `[-L, L]`:
half-open `[a_i, a_{i+1})` for `i < N - 1`, and closed `[a_{N-1}, L]` for `i = N - 1`. -/
noncomputable def cellSet (L : ℝ) (N : ℕ) (i : Fin N) : Set ℝ :=
  if i.val + 1 < N then
    Set.Ico (cellLeft L N i) (cellRight L N i)
  else
    Set.Icc (cellLeft L N i) L

/-- Cell index function mapping `x ∈ [-L, L]` to its unique cell `i : Fin N`. -/
noncomputable def cellIdx (L : ℝ) (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N :=
  ⟨min (Nat.floor ((x + L) / (2 * L / (N : ℝ)))) (N - 1), by omega⟩

lemma measurableSet_cellSet (L : ℝ) (N : ℕ) (i : Fin N) :
    MeasurableSet (cellSet L N i) := by
  unfold cellSet
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

lemma cellMid_mem_Icc {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (i : Fin N) :
    cellMid L N i ∈ Set.Icc (-L) L := by
  unfold cellMid
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hw : 0 ≤ 2 * L / (N : ℝ) := by positivity
  have hlo : 0 ≤ ((i.val : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) := by positivity
  have hi_le : (i.val : ℝ) + 1 / 2 ≤ (N : ℝ) := by
    have : (i.val + 1 : ℕ) ≤ N := i.isLt
    have hreal : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hhi : ((i.val : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ 2 * L := by
    calc ((i.val : ℝ) + 1 / 2) * (2 * L / (N : ℝ))
        ≤ (N : ℝ) * (2 * L / (N : ℝ)) := mul_le_mul_of_nonneg_right hi_le hw
      _ = 2 * L := mul_div_cancel₀ _ (ne_of_gt hN)
  constructor <;> linarith

lemma cellRight_le_L {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (i : Fin N) :
    cellRight L N i ≤ L := by
  unfold cellRight
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hw : 0 ≤ 2 * L / (N : ℝ) := by positivity
  have hi : ((i.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
  have hmul : ((i.val + 1 : ℕ) : ℝ) * (2 * L / (N : ℝ)) ≤ 2 * L := by
    calc ((i.val + 1 : ℕ) : ℝ) * (2 * L / (N : ℝ))
        ≤ (N : ℝ) * (2 * L / (N : ℝ)) := mul_le_mul_of_nonneg_right hi hw
      _ = 2 * L := mul_div_cancel₀ _ (ne_of_gt hN)
  linarith

lemma cellRight_last_eq_L (L : ℝ) (N : ℕ) (i : Fin N) (hi : ¬ i.val + 1 < N) :
    cellRight L N i = L := by
  unfold cellRight
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have heq : i.val + 1 = N := by omega
  rw [heq, mul_div_cancel₀ _ (ne_of_gt hN)]
  ring

lemma cellSet_subset_Icc {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (i : Fin N) :
    cellSet L N i ⊆ Set.Icc (-L) L := by
  intro x hx
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hleft : -L ≤ cellLeft L N i := by
    unfold cellLeft
    have : 0 ≤ (i.val : ℝ) * (2 * L / (N : ℝ)) := by positivity
    linarith
  unfold cellSet at hx
  split_ifs at hx with h
  · exact ⟨le_trans hleft hx.1, le_trans (le_of_lt hx.2) (cellRight_le_L hL N i)⟩
  · exact ⟨le_trans hleft hx.1, hx.2⟩

lemma pairwise_disjoint_cellSet {L : ℝ} (hL : 0 ≤ L) (N : ℕ) :
    Pairwise (fun i j : Fin N => Disjoint (cellSet L N i) (cellSet L N j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hw : 0 ≤ 2 * L / (N : ℝ) := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hi_lt : i.val + 1 < N := by omega
    unfold cellSet at hxi hxj
    simp only [hi_lt, ↓reduceIte] at hxi
    have hx_lt : x < cellRight L N i := hxi.2
    have hx_ge : cellLeft L N j ≤ x := by
      split_ifs at hxj
      · exact hxj.1
      · exact hxj.1
    have hord : cellRight L N i ≤ cellLeft L N j := by
      unfold cellRight cellLeft
      have hnat : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      nlinarith
    linarith
  · have hj_lt : j.val + 1 < N := by omega
    unfold cellSet at hxi hxj
    simp only [hj_lt, ↓reduceIte] at hxj
    have hx_lt : x < cellRight L N j := hxj.2
    have hx_ge : cellLeft L N i ≤ x := by
      split_ifs at hxi
      · exact hxi.1
      · exact hxi.1
    have hord : cellRight L N j ≤ cellLeft L N i := by
      unfold cellRight cellLeft
      have hnat : ((j.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      nlinarith
    linarith

lemma mem_cellSet_cellIdx {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc (-L) L) :
    x ∈ cellSet L N (cellIdx L N hN x) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw_pos : 0 < 2 * L / (N : ℝ) := by positivity
  set z : ℝ := (x + L) / (2 * L / (N : ℝ))
  have hz_nn : 0 ≤ z := div_nonneg (by linarith [hx.1]) (le_of_lt hw_pos)
  have hz_le : z ≤ (N : ℝ) := by
    dsimp only [z]
    rw [div_le_iff₀ hw_pos, mul_div_cancel₀ _ (ne_of_gt hN_pos)]
    linarith [hx.2]
  set idx : Fin N := cellIdx L N hN x
  have hidx_val : idx.val = min (Nat.floor z) (N - 1) := rfl
  by_cases hlt : x < L
  · have hz_lt : z < (N : ℝ) := by
      dsimp only [z]
      rw [div_lt_iff₀ hw_pos, mul_div_cancel₀ _ (ne_of_gt hN_pos)]
      linarith
    have hfl_lt : Nat.floor z < N := (Nat.floor_lt hz_nn).mpr hz_lt
    have hval : idx.val = Nat.floor z := by
      rw [hidx_val]
      exact min_eq_left (by omega)
    have hlo : (idx.val : ℝ) ≤ z := by rw [hval]; exact Nat.floor_le hz_nn
    have hhi : z < (idx.val : ℝ) + 1 := by rw [hval]; exact Nat.lt_floor_add_one z
    have hx_lo : cellLeft L N idx ≤ x := by
      unfold cellLeft
      have := (le_div_iff₀ hw_pos).mp hlo
      linarith
    have hx_hi : x < cellRight L N idx := by
      unfold cellRight
      have := (div_lt_iff₀ hw_pos).mp hhi
      push_cast
      linarith
    unfold cellSet
    split_ifs
    · exact ⟨hx_lo, hx_hi⟩
    · exact ⟨hx_lo, hx.2⟩
  · have hx_eq : x = L := le_antisymm hx.2 (le_of_not_gt hlt)
    have hz_eq : z = (N : ℝ) := by
      dsimp only [z]
      rw [hx_eq, div_eq_iff (ne_of_gt hw_pos), mul_div_cancel₀ _ (ne_of_gt hN_pos)]
      ring
    have hfl_eq : Nat.floor z = N := by
      rw [hz_eq]
      exact Nat.floor_natCast N
    have hval : idx.val = N - 1 := by
      rw [hidx_val, hfl_eq]
      omega
    have hnot : ¬ idx.val + 1 < N := by omega
    unfold cellSet
    simp only [hnot, ↓reduceIte]
    refine ⟨?_, hx.2⟩
    unfold cellLeft
    have hle : (idx.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt idx.isLt
    have hmul : (idx.val : ℝ) * (2 * L / (N : ℝ)) ≤ 2 * L := by
      calc (idx.val : ℝ) * (2 * L / (N : ℝ))
          ≤ (N : ℝ) * (2 * L / (N : ℝ)) := mul_le_mul_of_nonneg_right hle (le_of_lt hw_pos)
        _ = 2 * L := mul_div_cancel₀ _ (ne_of_gt hN_pos)
    linarith

lemma iUnion_cellSet {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N) :
    (⋃ i : Fin N, cellSet L N i) = Set.Icc (-L) L := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact cellSet_subset_Icc (le_of_lt hL) N i hi
  · intro hx
    exact ⟨cellIdx L N hN x, mem_cellSet_cellIdx hL N hN hx⟩

lemma cellIdx_eq_of_mem_cellSet {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N)
    {i : Fin N} {x : ℝ} (hx : x ∈ cellSet L N i) :
    cellIdx L N hN x = i := by
  have hx_Icc : x ∈ Set.Icc (-L) L := cellSet_subset_Icc (le_of_lt hL) N i hx
  have hx_idx : x ∈ cellSet L N (cellIdx L N hN x) := mem_cellSet_cellIdx hL N hN hx_Icc
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_cellSet (le_of_lt hL) N hne) hx_idx hx

lemma abs_sub_cellMid_le {L : ℝ} (_hL : 0 ≤ L) (N : ℕ) (i : Fin N)
    {x : ℝ} (hx : x ∈ cellSet L N i) :
    |x - cellMid L N i| ≤ (2 * L / (N : ℝ)) / 2 := by
  have hbounds : cellLeft L N i ≤ x ∧ x ≤ cellRight L N i := by
    unfold cellSet at hx
    split_ifs at hx with h
    · exact ⟨hx.1, le_of_lt hx.2⟩
    · rw [cellRight_last_eq_L L N i h]
      exact hx
  have hlo : cellMid L N i - (2 * L / (N : ℝ)) / 2 = cellLeft L N i := by
    unfold cellMid cellLeft; ring
  have hhi : cellMid L N i + (2 * L / (N : ℝ)) / 2 = cellRight L N i := by
    unfold cellMid cellRight; push_cast; ring
  rw [abs_le]
  constructor <;> linarith

lemma exists_cellMid_abs_sub_le {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc (-L) L) :
    ∃ i : Fin N, |x - cellMid L N i| ≤ (2 * L / (N : ℝ)) / 2 :=
  ⟨cellIdx L N hN x, abs_sub_cellMid_le (le_of_lt hL) N _ (mem_cellSet_cellIdx hL N hN hx)⟩

/-! #### Specialized `u`-cells, `u`-midpoints, and `t`-midpoints -/

/-- The `i`-th uniform cell of `[-R, R]` for `u` (and `v`). -/
noncomputable def uCell (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) : Set ℝ :=
  cellSet (stageR k σ p : ℝ) (gridNu k σ p) i

/-- Midpoint of the `i`-th cell of `[-R, R]`. -/
noncomputable def uMid (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) : ℝ :=
  cellMid (stageR k σ p : ℝ) (gridNu k σ p) i

/-- Cell index of `u ∈ [-R, R]` in the uniform `u`-partition. -/
noncomputable def uCellIdx (k σ : ℝ) (p : ℕ) (u : ℝ) : Fin (gridNu k σ p) :=
  cellIdx (stageR k σ p : ℝ) (gridNu k σ p) (gridNu_pos k σ p) u

/-- Midpoint of the `j`-th cell of `[-T, T]`. -/
noncomputable def tMid (k σ : ℝ) (p : ℕ) (j : Fin (gridNt k σ p)) : ℝ :=
  cellMid (stageT k σ p : ℝ) (gridNt k σ p) j

lemma stageR_pos_real (k σ : ℝ) (p : ℕ) : (0 : ℝ) < (stageR k σ p : ℝ) := by
  have := stageR_ge_two k σ p
  have : (2 : ℝ) ≤ (stageR k σ p : ℝ) := by exact_mod_cast this
  linarith

lemma stageT_pos_real (k σ : ℝ) (p : ℕ) : (0 : ℝ) < (stageT k σ p : ℝ) := by
  unfold stageT
  exact_mod_cast Nat.succ_pos _

lemma measurableSet_uCell (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) :
    MeasurableSet (uCell k σ p i) :=
  measurableSet_cellSet _ _ i

lemma pairwise_disjoint_uCell (k σ : ℝ) (p : ℕ) :
    Pairwise (fun i j : Fin (gridNu k σ p) => Disjoint (uCell k σ p i) (uCell k σ p j)) :=
  pairwise_disjoint_cellSet (le_of_lt (stageR_pos_real k σ p)) _

lemma iUnion_uCell (k σ : ℝ) (p : ℕ) :
    (⋃ i : Fin (gridNu k σ p), uCell k σ p i) = Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) :=
  iUnion_cellSet (stageR_pos_real k σ p) _ (gridNu_pos k σ p)

lemma uMid_mem_Icc (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) :
    uMid k σ p i ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) :=
  cellMid_mem_Icc (le_of_lt (stageR_pos_real k σ p)) _ i

lemma tMid_mem_Icc (k σ : ℝ) (p : ℕ) (j : Fin (gridNt k σ p)) :
    tMid k σ p j ∈ Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ) :=
  cellMid_mem_Icc (le_of_lt (stageT_pos_real k σ p)) _ j

lemma abs_sub_uMid_le (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p))
    {u : ℝ} (hu : u ∈ uCell k σ p i) :
    |u - uMid k σ p i| ≤ stageRho k σ p / 2 := by
  unfold uMid
  have h1 := abs_sub_cellMid_le (le_of_lt (stageR_pos_real k σ p)) (gridNu k σ p) i hu
  have h2 := u_cellWidth_le_rho k σ p
  linarith

lemma exists_tMid_abs_sub_le (k σ : ℝ) (p : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ)) :
    ∃ j : Fin (gridNt k σ p), |t - tMid k σ p j| ≤ stageRho k σ p / 2 := by
  rcases exists_cellMid_abs_sub_le (stageT_pos_real k σ p) (gridNt k σ p) (gridNt_pos k σ p) ht
    with ⟨j, hj⟩
  exact ⟨j, by unfold tMid; linarith [t_cellWidth_le_rho k σ p]⟩

/-! #### Pointwise box sup & Lipschitz estimates for `a(u, t)` and `h(t, v)` -/

/-- First-stage quadratic box integrand `a(u, t) = k (t - σ u)²`. -/
def aBox (k σ u t : ℝ) : ℝ :=
  k * (t - σ * u) ^ 2

/-- Second-stage quadratic box integrand `h(t, v) = (t - g_rep(t + v))²`. -/
noncomputable def hBox (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (t v : ℝ) : ℝ :=
  (t - g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) (t + v)) ^ 2

lemma aBox_nonneg {k : ℝ} (hk : 0 ≤ k) (σ u t : ℝ) : 0 ≤ aBox k σ u t :=
  mul_nonneg hk (sq_nonneg _)

lemma hBox_nonneg (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p)) (t v : ℝ) :
    0 ≤ hBox k σ p r t v :=
  sq_nonneg _

lemma aBox_le {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ)
    {u t : ℝ} (hu : |u| ≤ (stageR k σ p : ℝ)) (ht : |t| ≤ (stageT k σ p : ℝ)) :
    aBox k σ u t ≤ k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) ^ 2 := by
  unfold aBox
  have habs : |t - σ * u| ≤ (stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ) := by
    have h1 : |t - σ * u| ≤ |t| + |σ * u| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg hσ] at h1
    nlinarith
  have hsq : (t - σ * u) ^ 2 ≤ ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact mul_le_mul_of_nonneg_left hsq hk

lemma abs_sub_g_rep_le_W (k σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    {t v : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) (hv : |v| ≤ (stageR k σ p : ℝ)) :
    |t - g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) (t + v)| ≤
      (stageW k σ p : ℝ) := by
  have hg : |g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) (t + v)| ≤
      2 * |t + v| + (BParam σ : ℝ) :=
    abs_clippedDecoder_le (BParam_nonneg σ) _ _ _ _
  have h1 : |t - g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) (t + v)| ≤
      |t| + |g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) (t + v)| :=
    abs_sub _ _
  have h2 : |t + v| ≤ |t| + |v| := abs_add_le _ _
  have hW : (stageW k σ p : ℝ) =
      3 * (stageT k σ p : ℝ) + 2 * (stageR k σ p : ℝ) + (BParam σ : ℝ) + 1 := by
    unfold stageW; push_cast; ring
  linarith

lemma hBox_le (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    {t v : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) (hv : |v| ≤ (stageR k σ p : ℝ)) :
    hBox k σ p r t v ≤ (stageW k σ p : ℝ) ^ 2 := by
  unfold hBox
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_g_rep_le_W k σ p r ht hv) 2

lemma abs_aBox_sub_le {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ)
    {u₁ u₂ t₁ t₂ δ : ℝ}
    (hu₁ : |u₁| ≤ (stageR k σ p : ℝ)) (hu₂ : |u₂| ≤ (stageR k σ p : ℝ))
    (ht₁ : |t₁| ≤ (stageT k σ p : ℝ)) (ht₂ : |t₂| ≤ (stageT k σ p : ℝ))
    (hdu : |u₁ - u₂| ≤ δ) (hdt : |t₁ - t₂| ≤ δ) :
    |aBox k σ u₁ t₁ - aBox k σ u₂ t₂| ≤
      2 * k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) * (1 + σ) * δ := by
  unfold aBox
  have hfac : k * (t₁ - σ * u₁) ^ 2 - k * (t₂ - σ * u₂) ^ 2 =
      k * (((t₁ - σ * u₁) + (t₂ - σ * u₂)) * ((t₁ - t₂) - σ * (u₁ - u₂))) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg hk]
  have hsum : |(t₁ - σ * u₁) + (t₂ - σ * u₂)| ≤
      2 * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) := by
    have h1 : |t₁ - σ * u₁| ≤ (stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ) := by
      have := abs_sub t₁ (σ * u₁)
      rw [abs_mul, abs_of_nonneg hσ] at this
      nlinarith
    have h2 : |t₂ - σ * u₂| ≤ (stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ) := by
      have := abs_sub t₂ (σ * u₂)
      rw [abs_mul, abs_of_nonneg hσ] at this
      nlinarith
    have := abs_add_le (t₁ - σ * u₁) (t₂ - σ * u₂)
    linarith
  have hdiff : |(t₁ - t₂) - σ * (u₁ - u₂)| ≤ (1 + σ) * δ := by
    have h1 : |(t₁ - t₂) - σ * (u₁ - u₂)| ≤ |t₁ - t₂| + |σ * (u₁ - u₂)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg hσ] at h1
    nlinarith
  have hnn : 0 ≤ 2 * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) := by positivity
  calc k * (|(t₁ - σ * u₁) + (t₂ - σ * u₂)| * |(t₁ - t₂) - σ * (u₁ - u₂)|)
      ≤ k * ((2 * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ))) * ((1 + σ) * δ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hsum hdiff (abs_nonneg _) hnn) hk
    _ = 2 * k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) * (1 + σ) * δ := by ring

lemma abs_hBox_sub_le (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    {t₁ t₂ v₁ v₂ δ : ℝ}
    (ht₁ : |t₁| ≤ (stageT k σ p : ℝ)) (ht₂ : |t₂| ≤ (stageT k σ p : ℝ))
    (hv₁ : |v₁| ≤ (stageR k σ p : ℝ)) (hv₂ : |v₂| ≤ (stageR k σ p : ℝ))
    (hdt : |t₁ - t₂| ≤ δ) (hdv : |v₁ - v₂| ≤ δ) :
    |hBox k σ p r t₁ v₁ - hBox k σ p r t₂ v₂| ≤
      2 * (stageW k σ p : ℝ) * (1 + 2 * stageG k σ p) * δ := by
  set g := g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)
  unfold hBox
  have hfac : (t₁ - g (t₁ + v₁)) ^ 2 - (t₂ - g (t₂ + v₂)) ^ 2 =
      ((t₁ - g (t₁ + v₁)) + (t₂ - g (t₂ + v₂))) * ((t₁ - t₂) - (g (t₁ + v₁) - g (t₂ + v₂))) := by
    ring
  rw [hfac, abs_mul]
  have hsum : |(t₁ - g (t₁ + v₁)) + (t₂ - g (t₂ + v₂))| ≤ 2 * (stageW k σ p : ℝ) := by
    have h1 := abs_sub_g_rep_le_W k σ p r ht₁ hv₁
    have h2 := abs_sub_g_rep_le_W k σ p r ht₂ hv₂
    have htri := abs_add_le (t₁ - g (t₁ + v₁)) (t₂ - g (t₂ + v₂))
    linarith
  have hy₁ : t₁ + v₁ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ) := by
    rw [Set.mem_Icc, ← abs_le]
    have hS : (stageS k σ p : ℝ) = (stageT k σ p : ℝ) + (stageR k σ p : ℝ) := by
      unfold stageS; push_cast; ring
    have := abs_add_le t₁ v₁
    linarith
  have hy₂ : t₂ + v₂ ∈ Set.Icc (-(stageS k σ p : ℝ)) (stageS k σ p : ℝ) := by
    rw [Set.mem_Icc, ← abs_le]
    have hS : (stageS k σ p : ℝ) = (stageT k σ p : ℝ) + (stageR k σ p : ℝ) := by
      unfold stageS; push_cast; ring
    have := abs_add_le t₂ v₂
    linarith
  have hglip : |g (t₁ + v₁) - g (t₂ + v₂)| ≤ stageG k σ p * |(t₁ + v₁) - (t₂ + v₂)| :=
    g_rep_lip_on_Icc_S k σ p r _ hy₁ _ hy₂
  have hy_diff : |(t₁ + v₁) - (t₂ + v₂)| ≤ 2 * δ := by
    have h1 : (t₁ + v₁) - (t₂ + v₂) = (t₁ - t₂) + (v₁ - v₂) := by ring
    rw [h1]
    have := abs_add_le (t₁ - t₂) (v₁ - v₂)
    linarith
  have hdiff : |(t₁ - t₂) - (g (t₁ + v₁) - g (t₂ + v₂))| ≤ (1 + 2 * stageG k σ p) * δ := by
    have hG : 0 ≤ stageG k σ p := stageG_nonneg k σ p
    have h1 : |(t₁ - t₂) - (g (t₁ + v₁) - g (t₂ + v₂))| ≤
        |t₁ - t₂| + |g (t₁ + v₁) - g (t₂ + v₂)| := abs_sub _ _
    have h2 : stageG k σ p * |(t₁ + v₁) - (t₂ + v₂)| ≤ stageG k σ p * (2 * δ) :=
      mul_le_mul_of_nonneg_left hy_diff hG
    linarith
  calc |(t₁ - g (t₁ + v₁)) + (t₂ - g (t₂ + v₂))| * |(t₁ - t₂) - (g (t₁ + v₁) - g (t₂ + v₂))|
      ≤ (2 * (stageW k σ p : ℝ)) * ((1 + 2 * stageG k σ p) * δ) :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
    _ = 2 * (stageW k σ p : ℝ) * (1 + 2 * stageG k σ p) * δ := by ring

/-! ### Section 3: Rational cell masses, rational table entries, `tableScore`, and `rowPolicy` -/

/-- Exact standard Gaussian mass of the `i`-th `u`-cell. -/
noncomputable def uCellMass (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) : ℝ :=
  (stdGauss (uCell k σ p i)).toReal

lemma uCellMass_nonneg (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) :
    0 ≤ uCellMass k σ p i :=
  ENNReal.toReal_nonneg

lemma sum_uCellMass_eq (k σ : ℝ) (p : ℕ) :
    (∑ i : Fin (gridNu k σ p), uCellMass k σ p i) =
      (stdGauss (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ))).toReal := by
  unfold uCellMass
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top stdGauss _)]
  congr 1
  rw [← iUnion_uCell k σ p]
  have h := measure_biUnion_finset (μ := stdGauss) (s := (Finset.univ : Finset (Fin (gridNu k σ p))))
    (f := uCell k σ p)
    (fun i _ j _ hij => pairwise_disjoint_uCell k σ p hij)
    (fun i _ => measurableSet_uCell k σ p i)
  simpa using h.symm

lemma sum_uCellMass_le_one (k σ : ℝ) (p : ℕ) :
    (∑ i : Fin (gridNu k σ p), uCellMass k σ p i) ≤ 1 := by
  rw [sum_uCellMass_eq]
  have hle : stdGauss (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ)) ≤ stdGauss Set.univ :=
    measure_mono (Set.subset_univ _)
  rw [measure_univ] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

lemma integral_Icc_eq_sum_uCell (k σ : ℝ) (p : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ)) stdGauss) :
    (∫ u in Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ), f u ∂stdGauss) =
      ∑ i : Fin (gridNu k σ p), ∫ u in uCell k σ p i, f u ∂stdGauss := by
  rw [← iUnion_uCell k σ p]
  have h := MeasureTheory.integral_biUnion_finset (μ := stdGauss)
    (t := (Finset.univ : Finset (Fin (gridNu k σ p))))
    (s := uCell k σ p)
    (fun i _ => measurableSet_uCell k σ p i)
    (fun i _ j _ hij => pairwise_disjoint_uCell k σ p hij)
    (fun i _ => hf.mono_set (cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ i))
  simpa using h

/-- Existence of a nonnegative rational lower approximation to `m ≥ 0` within `δ > 0`. -/
lemma exists_nonneg_rat_le_and_sub_lt {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 < δ) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ m ∧ m - (q : ℝ) < δ := by
  by_cases h0 : m = 0
  · refine ⟨0, by simp, by simp [h0], by simp [h0, hδ]⟩
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
    have hlt : max 0 (m - δ) < m := max_lt hm_pos (by linarith)
    rcases exists_rat_btwn hlt with ⟨q, hq1, hq2⟩
    refine ⟨q, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1), le_of_lt hq2, ?_⟩
    have : m - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    linarith

/-- Existence of a rational approximation to `x : ℝ` within `ε > 0`. -/
lemma exists_rat_abs_sub_lt (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, |(q : ℝ) - x| < ε := by
  rcases exists_rat_btwn (show x - ε < x + ε by linarith) with ⟨q, h1, h2⟩
  refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Per-cell mass deficit tolerance `δ_w = η / (8 * (max 0 P + 1) * N_u) > 0`. -/
noncomputable def massTol (k σ : ℝ) (p : ℕ) : ℝ :=
  stageEta p / (8 * (max 0 (stageP k σ p) + 1) * (gridNu k σ p : ℝ))

lemma massTol_pos (k σ : ℝ) (p : ℕ) : 0 < massTol k σ p := by
  unfold massTol
  have hη : 0 < stageEta p := stageEta_pos p
  have hN : (0 : ℝ) < (gridNu k σ p : ℝ) := Nat.cast_pos.mpr (gridNu_pos k σ p)
  have hP : 0 < max 0 (stageP k σ p) + 1 := by linarith [le_max_left 0 (stageP k σ p)]
  positivity

/-- Nonnegative rational lower approximation `wRat i : ℚ` to the Gaussian mass of cell `i`. -/
noncomputable def wRat (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) : ℚ :=
  Classical.choose (exists_nonneg_rat_le_and_sub_lt (uCellMass_nonneg k σ p i) (massTol_pos k σ p))

lemma wRat_nonneg (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) :
    0 ≤ (wRat k σ p i : ℝ) :=
  (Classical.choose_spec
    (exists_nonneg_rat_le_and_sub_lt (uCellMass_nonneg k σ p i) (massTol_pos k σ p))).1

lemma wRat_le_uCellMass (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) :
    (wRat k σ p i : ℝ) ≤ uCellMass k σ p i :=
  (Classical.choose_spec
    (exists_nonneg_rat_le_and_sub_lt (uCellMass_nonneg k σ p i) (massTol_pos k σ p))).2.1

lemma uCellMass_sub_wRat_lt (k σ : ℝ) (p : ℕ) (i : Fin (gridNu k σ p)) :
    uCellMass k σ p i - (wRat k σ p i : ℝ) < massTol k σ p :=
  (Classical.choose_spec
    (exists_nonneg_rat_le_and_sub_lt (uCellMass_nonneg k σ p i) (massTol_pos k σ p))).2.2

lemma sum_uCellMass_sub_wRat_lt {k : ℝ} (hk : 0 ≤ k) (σ : ℝ) (p : ℕ) :
    (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ))) <
      stageEta p / (8 * (stageP k σ p + 1)) := by
  have hne : (Finset.univ : Finset (Fin (gridNu k σ p))).Nonempty := by
    exact ⟨⟨0, gridNu_pos k σ p⟩, Finset.mem_univ _⟩
  have hlt : (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ))) <
      ∑ _i : Fin (gridNu k σ p), massTol k σ p :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => uCellMass_sub_wRat_lt k σ p i)
  have hsum : (∑ _i : Fin (gridNu k σ p), massTol k σ p) =
      stageEta p / (8 * (stageP k σ p + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold massTol
    have hP : max 0 (stageP k σ p) = stageP k σ p := max_eq_right (stageP_nonneg hk σ p)
    rw [hP]
    have hN : (gridNu k σ p : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (gridNu_pos k σ p))
    field_simp [hN]
  linarith

lemma sum_wRat_le_one (k σ : ℝ) (p : ℕ) :
    (∑ i : Fin (gridNu k σ p), (wRat k σ p i : ℝ)) ≤ 1 := by
  calc (∑ i : Fin (gridNu k σ p), (wRat k σ p i : ℝ))
      ≤ ∑ i : Fin (gridNu k σ p), uCellMass k σ p i :=
        Finset.sum_le_sum (fun i _ => wRat_le_uCellMass k σ p i)
    _ ≤ 1 := sum_uCellMass_le_one k σ p

/-- Rational approximation `aRat i j : ℚ` to `k * (tMid j - σ * uMid i)²` within `η / 8`. -/
noncomputable def aRat (k σ : ℝ) (p : ℕ)
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p)) : ℚ :=
  Classical.choose
    (exists_rat_abs_sub_lt (aBox k σ (uMid k σ p i) (tMid k σ p j))
      (div_pos (stageEta_pos p) (by norm_num : (0 : ℝ) < 8)))

lemma abs_aRat_sub_lt (k σ : ℝ) (p : ℕ)
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p)) :
    |(aRat k σ p i j : ℝ) - aBox k σ (uMid k σ p i) (tMid k σ p j)| < stageEta p / 8 :=
  Classical.choose_spec
    (exists_rat_abs_sub_lt (aBox k σ (uMid k σ p i) (tMid k σ p j))
      (div_pos (stageEta_pos p) (by norm_num : (0 : ℝ) < 8)))

/-- Rational approximation `hRat j q : ℚ` to `(tMid j - g_rep(tMid j + uMid q))²` within `η / 8`. -/
noncomputable def hRat (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (j : Fin (gridNt k σ p)) (q : Fin (gridNu k σ p)) : ℚ :=
  Classical.choose
    (exists_rat_abs_sub_lt (hBox k σ p r (tMid k σ p j) (uMid k σ p q))
      (div_pos (stageEta_pos p) (by norm_num : (0 : ℝ) < 8)))

lemma abs_hRat_sub_lt (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (j : Fin (gridNt k σ p)) (q : Fin (gridNu k σ p)) :
    |(hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q)| < stageEta p / 8 :=
  Classical.choose_spec
    (exists_rat_abs_sub_lt (hBox k σ p r (tMid k σ p j) (uMid k σ p q))
      (div_pos (stageEta_pos p) (by norm_num : (0 : ℝ) < 8)))

/-- Rational row score `aRat i j + ∑ q, wRat q * hRat j q`. -/
noncomputable def rowScore (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p)) : ℚ :=
  aRat k σ p i j + ∑ q : Fin (gridNu k σ p), wRat k σ p q * hRat k σ p r j q

lemma exists_bestRowIdx (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) :
    ∃ jStar : Fin (gridNt k σ p), ∀ j : Fin (gridNt k σ p),
      rowScore k σ p r i jStar ≤ rowScore k σ p r i j := by
  have hne : (Finset.univ : Finset (Fin (gridNt k σ p))).Nonempty :=
    ⟨⟨0, gridNt_pos k σ p⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (rowScore k σ p r i) hne with ⟨jStar, _, hjStar⟩
  exact ⟨jStar, fun j => hjStar j (Finset.mem_univ j)⟩

/-- Optimal action grid index minimizing `rowScore k σ p r i j` over `Fin (gridNt k σ p)`. -/
noncomputable def bestRowIdx (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) : Fin (gridNt k σ p) :=
  RationalTables.action (gridNt_pos k σ p) (rowScore k σ p r i)

lemma rowScore_bestRowIdx_le (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p)) :
    rowScore k σ p r i (bestRowIdx k σ p r i) ≤ rowScore k σ p r i j :=
  by
    unfold bestRowIdx
    rw [RationalTables.action_eq (gridNt_pos k σ p) (rowScore k σ p r i)]
    exact RationalTables.minimum_le _ _ j

/-- Finite rational midpoint table score `s_p(r) = ∑ i, wRat i * min_j rowScore i j`. -/
noncomputable def tableScore (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p)) : ℚ :=
  ∑ i : Fin (gridNu k σ p), wRat k σ p i * rowScore k σ p r i (bestRowIdx k σ p r i)

/-- Piecewise-constant row policy `f_p(x)`: selects `tMid (bestRowIdx i)` on `x / σ ∈ uCell i`,
and `0` outside `|x / σ| ≤ R`. -/
noncomputable def rowPolicy (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (x : ℝ) : ℝ :=
  if x / σ ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) then
    tMid k σ p (bestRowIdx k σ p r (uCellIdx k σ p (x / σ)))
  else 0

/-! ### Section 4: The three Section 2.4 error bounds and uniform envelope -/

/-- `rowPolicy k σ p r` is Borel measurable (finite sum of indicators of measurable intervals). -/
theorem measurable_rowPolicy (k σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    Measurable (rowPolicy k σ p r) := by
  have heq : rowPolicy k σ p r =
      fun x => ∑ i : Fin (gridNu k σ p),
        ((fun z : ℝ => z / σ) ⁻¹' (uCell k σ p i)).indicator
          (fun _ => tMid k σ p (bestRowIdx k σ p r i)) x := by
    ext x
    unfold rowPolicy
    split_ifs with hx
    · set i₀ := uCellIdx k σ p (x / σ)
      have hx_in : x / σ ∈ uCell k σ p i₀ :=
        mem_cellSet_cellIdx (stageR_pos_real k σ p) (gridNu k σ p) (gridNu_pos k σ p) hx
      rw [Finset.sum_eq_single i₀]
      · simp [Set.indicator, Set.mem_preimage, hx_in]
      · intro i _ hi
        have hnot : x / σ ∉ uCell k σ p i :=
          Set.disjoint_left.mp (pairwise_disjoint_uCell k σ p (Ne.symm hi)) hx_in
        simp [Set.indicator, Set.mem_preimage, hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · symm
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hnot : x / σ ∉ uCell k σ p i := fun hm =>
        hx (cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ i hm)
      simp [Set.indicator, Set.mem_preimage, hnot]
  rw [heq]
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  have hmeas_set : MeasurableSet ((fun z : ℝ => z / σ) ⁻¹' (uCell k σ p i)) :=
    (measurableSet_uCell k σ p i).preimage (measurable_id.div_const σ)
  exact measurable_const.indicator hmeas_set

/-- Exact midpoint row score using exact Gaussian cell masses and exact `aBox, hBox`. -/
noncomputable def exactRowScore (k σ : ℝ) (p : ℕ) (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p)) : ℝ :=
  aBox k σ (uMid k σ p i) (tMid k σ p j) +
    ∑ q : Fin (gridNu k σ p),
      uCellMass k σ p q * hBox k σ p r (tMid k σ p j) (uMid k σ p q)

/-- Numeric rounding error for each row score: `|rowScore i j - exactRowScore i j| < 3 η / 8`. -/
lemma abs_rowScore_sub_exactRowScore_lt {k : ℝ} (hk : 0 ≤ k) (σ : ℝ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p)) :
    |(rowScore k σ p r i j : ℝ) - exactRowScore k σ p r i j| < 3 * stageEta p / 8 := by
  unfold rowScore exactRowScore
  push_cast
  have hsplit :
      ((aRat k σ p i j : ℝ) + ∑ q : Fin (gridNu k σ p), (wRat k σ p q : ℝ) * (hRat k σ p r j q : ℝ)) -
        (aBox k σ (uMid k σ p i) (tMid k σ p j) +
          ∑ q : Fin (gridNu k σ p), uCellMass k σ p q * hBox k σ p r (tMid k σ p j) (uMid k σ p q)) =
      ((aRat k σ p i j : ℝ) - aBox k σ (uMid k σ p i) (tMid k σ p j)) +
        (∑ q : Fin (gridNu k σ p),
          (wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q))) -
        (∑ q : Fin (gridNu k σ p),
          (uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q)) := by
    have hsum :
        (∑ q : Fin (gridNu k σ p), (wRat k σ p q : ℝ) * (hRat k σ p r j q : ℝ)) -
          (∑ q : Fin (gridNu k σ p), uCellMass k σ p q * hBox k σ p r (tMid k σ p j) (uMid k σ p q)) =
        ∑ q : Fin (gridNu k σ p),
          ((wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q)) -
            (uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun q _ => by ring)
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  rw [hsplit]
  have h1 : |(aRat k σ p i j : ℝ) - aBox k σ (uMid k σ p i) (tMid k σ p j)| < stageEta p / 8 :=
    abs_aRat_sub_lt k σ p i j
  have h2 : |∑ q : Fin (gridNu k σ p),
      (wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q))| ≤
      stageEta p / 8 := by
    calc |∑ q : Fin (gridNu k σ p),
            (wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q))|
        ≤ ∑ q : Fin (gridNu k σ p),
            |(wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin (gridNu k σ p), (wRat k σ p q : ℝ) * (stageEta p / 8) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [abs_mul, abs_of_nonneg (wRat_nonneg k σ p q)]
          exact mul_le_mul_of_nonneg_left (le_of_lt (abs_hRat_sub_lt k σ p r j q))
            (wRat_nonneg k σ p q)
      _ = (∑ q : Fin (gridNu k σ p), (wRat k σ p q : ℝ)) * (stageEta p / 8) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (stageEta p / 8) :=
          mul_le_mul_of_nonneg_right (sum_wRat_le_one k σ p) (by linarith [stageEta_pos p])
      _ = stageEta p / 8 := one_mul _
  have h3 : |∑ q : Fin (gridNu k σ p),
      (uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q)| <
      stageEta p / 8 := by
    have hP_ge : (stageW k σ p : ℝ) ^ 2 ≤ stageP k σ p + 1 := by
      unfold stageP
      have : 0 ≤ k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) ^ 2 := by positivity
      linarith
    have hP_pos : 0 < stageP k σ p + 1 := by linarith [stageP_nonneg hk σ p]
    have hsum_le :
        |∑ q : Fin (gridNu k σ p),
            (uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q)| ≤
          (∑ q : Fin (gridNu k σ p), (uCellMass k σ p q - (wRat k σ p q : ℝ))) * (stageP k σ p + 1) := by
      rw [Finset.sum_mul]
      calc |∑ q : Fin (gridNu k σ p),
              (uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q)|
          ≤ ∑ q : Fin (gridNu k σ p),
              |(uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q : Fin (gridNu k σ p),
              (uCellMass k σ p q - (wRat k σ p q : ℝ)) * (stageP k σ p + 1) := by
            refine Finset.sum_le_sum (fun q _ => ?_)
            have hdiff_nn : 0 ≤ uCellMass k σ p q - (wRat k σ p q : ℝ) :=
              sub_nonneg.mpr (wRat_le_uCellMass k σ p q)
            rw [abs_mul, abs_of_nonneg hdiff_nn, abs_of_nonneg (hBox_nonneg k σ p r _ _)]
            have hh_le : hBox k σ p r (tMid k σ p j) (uMid k σ p q) ≤ (stageW k σ p : ℝ) ^ 2 :=
              hBox_le k σ p r (abs_le.mpr (tMid_mem_Icc k σ p j)) (abs_le.mpr (uMid_mem_Icc k σ p q))
            exact mul_le_mul_of_nonneg_left (le_trans hh_le hP_ge) hdiff_nn
    have hdef := sum_uCellMass_sub_wRat_lt hk σ p
    have hmul : (∑ q : Fin (gridNu k σ p), (uCellMass k σ p q - (wRat k σ p q : ℝ))) *
        (stageP k σ p + 1) < (stageEta p / (8 * (stageP k σ p + 1))) * (stageP k σ p + 1) :=
      mul_lt_mul_of_pos_right hdef hP_pos
    have hsimp : (stageEta p / (8 * (stageP k σ p + 1))) * (stageP k σ p + 1) = stageEta p / 8 := by
      have hne : stageP k σ p + 1 ≠ 0 := ne_of_gt hP_pos
      field_simp [hne]
    linarith
  have htri1 := abs_sub
    (((aRat k σ p i j : ℝ) - aBox k σ (uMid k σ p i) (tMid k σ p j)) +
      ∑ q : Fin (gridNu k σ p),
        (wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q)))
    (∑ q : Fin (gridNu k σ p),
      (uCellMass k σ p q - (wRat k σ p q : ℝ)) * hBox k σ p r (tMid k σ p j) (uMid k σ p q))
  have htri2 := abs_add_le
    ((aRat k σ p i j : ℝ) - aBox k σ (uMid k σ p i) (tMid k σ p j))
    (∑ q : Fin (gridNu k σ p),
      (wRat k σ p q : ℝ) * ((hRat k σ p r j q : ℝ) - hBox k σ p r (tMid k σ p j) (uMid k σ p q)))
  linarith

/-- Mesh error between `exactRowScore i j` and `Q_trunc (σ * u) t` when `u ∈ uCell i` and
`|t - tMid j| ≤ ρ / 2`: bounded strictly by `η / 8`. -/
lemma abs_exactRowScore_sub_Q_trunc_lt {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p))
    {u t : ℝ} (hu : u ∈ uCell k σ p i) (ht : t ∈ Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ))
    (hdt : |t - tMid k σ p j| ≤ stageRho k σ p / 2) :
    |exactRowScore k σ p r i j -
      Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
        (repCode (stageM k σ p) (stageL k σ p) r) (σ * u) t| < stageEta p / 8 := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hc_rep : c_rep ∈ CodeCube := repCode_mem_codeCube _ _ r
  have hu_Icc : u ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) :=
    cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ i hu
  have hR_eq : R_trunc (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep t =
      ∑ q : Fin (gridNu k σ p), ∫ v in uCell k σ p q, hBox k σ p r t v ∂stdGauss := by
    unfold R_trunc hBox
    exact integral_Icc_eq_sum_uCell k σ p (integrable_risk_integrand (BParam_nonneg σ) _ hc_rep t).integrableOn
  have hsplit :
      exactRowScore k σ p r i j -
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) t =
      (aBox k σ (uMid k σ p i) (tMid k σ p j) - aBox k σ u t) +
        ∑ q : Fin (gridNu k σ p),
          ∫ v in uCell k σ p q, (hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v) ∂stdGauss := by
    unfold exactRowScore Q_trunc aBox
    rw [hR_eq]
    have hsum_eq :
        (∑ q : Fin (gridNu k σ p),
          uCellMass k σ p q * hBox k σ p r (tMid k σ p j) (uMid k σ p q)) -
        (∑ q : Fin (gridNu k σ p), ∫ v in uCell k σ p q, hBox k σ p r t v ∂stdGauss) =
        ∑ q : Fin (gridNu k σ p),
          ∫ v in uCell k σ p q, (hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v) ∂stdGauss := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hconst : uCellMass k σ p q * hBox k σ p r (tMid k σ p j) (uMid k σ p q) =
          ∫ _v in uCell k σ p q, hBox k σ p r (tMid k σ p j) (uMid k σ p q) ∂stdGauss := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
        rfl
      have hint_h : IntegrableOn (fun v : ℝ => hBox k σ p r t v) (uCell k σ p q) stdGauss :=
        (integrable_risk_integrand (BParam_nonneg σ) (HParam σ : ℝ) hc_rep t).integrableOn
      rw [hconst, ← integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hint_h]
    linarith
  rw [hsplit]
  have hdu : |uMid k σ p i - u| ≤ stageRho k σ p / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_uMid_le k σ p i hu
  have hdt' : |tMid k σ p j - t| ≤ stageRho k σ p / 2 := by
    rw [abs_sub_comm]; exact hdt
  have h1 : |aBox k σ (uMid k σ p i) (tMid k σ p j) - aBox k σ u t| ≤
      2 * k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) * (1 + σ) * (stageRho k σ p / 2) :=
    abs_aBox_sub_le hk hσ p (abs_le.mpr (uMid_mem_Icc k σ p i)) (abs_le.mpr hu_Icc)
      (abs_le.mpr (tMid_mem_Icc k σ p j)) (abs_le.mpr ht) hdu hdt'
  have h2 : |∑ q : Fin (gridNu k σ p),
      ∫ v in uCell k σ p q, (hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v) ∂stdGauss| ≤
      2 * (stageW k σ p : ℝ) * (1 + 2 * stageG k σ p) * (stageRho k σ p / 2) := by
    set C_h : ℝ := 2 * (stageW k σ p : ℝ) * (1 + 2 * stageG k σ p) * (stageRho k σ p / 2)
    have hC_nn : 0 ≤ C_h := by
      have hG := stageG_nonneg k σ p
      have hρ := stageRho_pos k σ p
      positivity
    calc |∑ q : Fin (gridNu k σ p),
            ∫ v in uCell k σ p q, (hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v) ∂stdGauss|
        ≤ ∑ q : Fin (gridNu k σ p),
            |∫ v in uCell k σ p q, (hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v) ∂stdGauss| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin (gridNu k σ p), C_h * uCellMass k σ p q := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          have hnorm := norm_setIntegral_le_of_norm_le_const (s := uCell k σ p q)
            (measure_lt_top stdGauss _)
            (f := fun v => hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v)
            (C := C_h) (fun v hv => by
              rw [Real.norm_eq_abs]
              have hv_Icc : v ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) :=
                cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ q hv
              have hdv : |uMid k σ p q - v| ≤ stageRho k σ p / 2 := by
                rw [abs_sub_comm]; exact abs_sub_uMid_le k σ p q hv
              exact abs_hBox_sub_le k σ p r
                (abs_le.mpr (tMid_mem_Icc k σ p j)) (abs_le.mpr ht)
                (abs_le.mpr (uMid_mem_Icc k σ p q)) (abs_le.mpr hv_Icc)
                hdt' hdv)
          rw [Real.norm_eq_abs, Measure.real] at hnorm
          exact hnorm
      _ = C_h * (∑ q : Fin (gridNu k σ p), uCellMass k σ p q) := by rw [← Finset.mul_sum]
      _ ≤ C_h * 1 := mul_le_mul_of_nonneg_left (sum_uCellMass_le_one k σ p) hC_nn
      _ = C_h := mul_one _
  have htri := abs_add_le
    (aBox k σ (uMid k σ p i) (tMid k σ p j) - aBox k σ u t)
    (∑ q : Fin (gridNu k σ p),
      ∫ v in uCell k σ p q, (hBox k σ p r (tMid k σ p j) (uMid k σ p q) - hBox k σ p r t v) ∂stdGauss)
  have hE_lt := four_mul_stageE_mul_stageRho_lt_eta hk hσ p
  unfold stageE at hE_lt
  linarith

/-- Combined numeric + mesh error: for `u ∈ uCell i`, `t ∈ [-T, T]`, `|t - tMid j| ≤ ρ / 2`,
`|(rowScore i j : ℝ) - Q_trunc (σ * u) t| < η / 2`. -/
lemma abs_rowScore_sub_Q_trunc_lt {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) (j : Fin (gridNt k σ p))
    {u t : ℝ} (hu : u ∈ uCell k σ p i) (ht : t ∈ Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ))
    (hdt : |t - tMid k σ p j| ≤ stageRho k σ p / 2) :
    |(rowScore k σ p r i j : ℝ) -
      Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
        (repCode (stageM k σ p) (stageL k σ p) r) (σ * u) t| < stageEta p / 2 := by
  have h1 := abs_rowScore_sub_exactRowScore_lt hk σ p r i j
  have h2 := abs_exactRowScore_sub_Q_trunc_lt hk hσ p r i j hu ht hdt
  have htri :
      |(rowScore k σ p r i j : ℝ) -
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
          (repCode (stageM k σ p) (stageL k σ p) r) (σ * u) t| ≤
      |(rowScore k σ p r i j : ℝ) - exactRowScore k σ p r i j| +
      |exactRowScore k σ p r i j -
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
          (repCode (stageM k σ p) (stageL k σ p) r) (σ * u) t| := by
    have : (rowScore k σ p r i j : ℝ) -
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
          (repCode (stageM k σ p) (stageL k σ p) r) (σ * u) t =
      ((rowScore k σ p r i j : ℝ) - exactRowScore k σ p r i j) +
      (exactRowScore k σ p r i j -
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
          (repCode (stageM k σ p) (stageL k σ p) r) (σ * u) t) := by ring
    rw [this]
    exact abs_add_le _ _
  linarith

/-- Pointwise row minimum vs `m_trunc`: for `u ∈ uCell i`,
`|(rowScore i (bestRowIdx i) : ℝ) - m_trunc c_rep (σ * u)| ≤ η / 2`. -/
lemma abs_bestRowScore_sub_m_trunc_le {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    (i : Fin (gridNu k σ p)) {u : ℝ} (hu : u ∈ uCell k σ p i) :
    |(rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ) -
      m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
        (repCode (stageM k σ p) (stageL k σ p) r) (σ * u)| ≤ stageEta p / 2 := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  set T : ℝ := (stageT k σ p : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hKne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
  have hQbdd : BddBelow ((Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u)) '' Set.Icc (-T) T) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg hk _ _ _ c_rep (σ * u) t⟩
  rw [abs_le]
  constructor
  · -- Lower bound: m_trunc ≤ rowScore (bestRowIdx i) + η / 2
    set jStar := bestRowIdx k σ p r i
    have ht_mem : tMid k σ p jStar ∈ Set.Icc (-T) T := tMid_mem_Icc k σ p jStar
    have hinf_le : m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) T c_rep (σ * u) ≤
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) (tMid k σ p jStar) :=
      csInf_le hQbdd ⟨tMid k σ p jStar, ht_mem, rfl⟩
    have hdt : |tMid k σ p jStar - tMid k σ p jStar| ≤ stageRho k σ p / 2 := by
      simp only [sub_self, abs_zero]
      linarith [stageRho_pos k σ p]
    have herr := (abs_lt.mp (abs_rowScore_sub_Q_trunc_lt hk hσ p r i jStar hu ht_mem hdt)).1
    linarith
  · -- Upper bound: rowScore (bestRowIdx i) - η / 2 ≤ m_trunc
    have hle : (rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ) - stageEta p / 2 ≤
        m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) T c_rep (σ * u) := by
      unfold m_trunc
      refine le_csInf (hKne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases exists_tMid_abs_sub_le k σ p ht with ⟨j, hdt⟩
      have hmin : (rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ) ≤ (rowScore k σ p r i j : ℝ) := by
        exact_mod_cast rowScore_bestRowIdx_le k σ p r i j
      have herr := (abs_lt.mp (abs_rowScore_sub_Q_trunc_lt hk hσ p r i j hu ht hdt)).2
      linarith
    linarith

/-- Uniform bound on optimal row scores: `|(rowScore i (bestRowIdx i) : ℝ)| ≤ stageP + 1`. -/
lemma abs_bestRowScore_le_stageP_add_one {k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) (i : Fin (gridNu k σ p)) :
    |(rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ)| ≤ stageP k σ p + 1 := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hu_mem : uMid k σ p i ∈ uCell k σ p i := by
    have hIcc := uMid_mem_Icc k σ p i
    have hN : (0 : ℝ) < (gridNu k σ p : ℝ) := Nat.cast_pos.mpr (gridNu_pos k σ p)
    have hw : 0 < 2 * (stageR k σ p : ℝ) / (gridNu k σ p : ℝ) := by
      have := stageR_pos_real k σ p; positivity
    unfold uCell cellSet uMid cellMid cellLeft cellRight
    split_ifs with h
    · constructor
      · linarith
      · push_cast; linarith
    · constructor
      · linarith
      · exact hIcc.2
  have hm_nn : 0 ≤ m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
      c_rep (σ * uMid k σ p i) :=
    m_trunc_nonneg hk (Nat.cast_nonneg _) _ _ _ c_rep _
  have hm_le : m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
      c_rep (σ * uMid k σ p i) ≤ stageP k σ p := by
    have hQbdd : BddBelow ((Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep
        (σ * uMid k σ p i)) '' Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ)) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg hk _ _ _ c_rep _ t⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ) :=
      ⟨by linarith [stageT_pos_real k σ p], le_of_lt (stageT_pos_real k σ p)⟩
    have hle1 : m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
        c_rep (σ * uMid k σ p i) ≤
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * uMid k σ p i) 0 :=
      csInf_le hQbdd ⟨0, h0, rfl⟩
    have ha : aBox k σ (uMid k σ p i) 0 ≤ k * ((stageT k σ p : ℝ) + σ * (stageR k σ p : ℝ)) ^ 2 :=
      aBox_le hk hσ p (abs_le.mpr (uMid_mem_Icc k σ p i)) (by rw [abs_zero]; exact Nat.cast_nonneg _)
    have hR : R_trunc (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep 0 ≤
        (stageW k σ p : ℝ) ^ 2 := by
      unfold R_trunc
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (s := Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ))
        (measure_lt_top stdGauss _)
        (f := fun v => (0 - g_c (BParam σ : ℝ) (HParam σ : ℝ) c_rep (0 + v)) ^ 2)
        (C := (stageW k σ p : ℝ) ^ 2)
        (fun v hv => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hBox_le k σ p r (by rw [abs_zero]; exact Nat.cast_nonneg _) (abs_le.mpr hv))
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)),
          Measure.real] at hnorm
      have hprob : (stdGauss (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ))).toReal ≤ 1 := by
        rw [← sum_uCellMass_eq]; exact sum_uCellMass_le_one k σ p
      nlinarith [sq_nonneg (stageW k σ p : ℝ)]
    unfold Q_trunc at hle1
    unfold aBox at ha
    unfold stageP
    linarith
  have hdiff := abs_bestRowScore_sub_m_trunc_le hk hσ p r i hu_mem
  have hη_le : stageEta p ≤ 1 := by
    unfold stageEta
    have hpow : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    linarith
  rw [abs_le] at hdiff ⊢
  constructor <;> linarith

/-- Table score vs `M_trunc` for the representative code: `|(tableScore : ℝ) - M_trunc c_rep| < 5 η / 8`. -/
lemma abs_tableScore_sub_M_trunc_lt {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    |(tableScore k σ p r : ℝ) -
      M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
        (repCode (stageM k σ p) (stageL k σ p) r)| < 5 * stageEta p / 8 := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hc_rep : c_rep ∈ CodeCube := repCode_mem_codeCube _ _ r
  have hint : IntegrableOn (fun u : ℝ =>
      m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep (σ * u))
      (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ)) stdGauss :=
    ((continuous_m_trunc_in_x (BParam_nonneg σ) (Nat.cast_nonneg _) k _ _ hc_rep).comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hM_eq : M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep =
      ∑ i : Fin (gridNu k σ p),
        ∫ u in uCell k σ p i,
          m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep (σ * u)
            ∂stdGauss := by
    unfold M_trunc
    exact integral_Icc_eq_sum_uCell k σ p hint
  set rStar : Fin (gridNu k σ p) → ℝ := fun i => (rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ)
  have htable : (tableScore k σ p r : ℝ) = ∑ i : Fin (gridNu k σ p), (wRat k σ p i : ℝ) * rStar i := by
    unfold tableScore; push_cast; rfl
  have hsplit :
      (tableScore k σ p r : ℝ) -
        M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep =
      (∑ i : Fin (gridNu k σ p), ((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i) +
      (∑ i : Fin (gridNu k σ p),
        ∫ u in uCell k σ p i,
          (rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
            c_rep (σ * u)) ∂stdGauss) := by
    rw [htable, hM_eq]
    have hsum2 :
        (∑ i : Fin (gridNu k σ p), uCellMass k σ p i * rStar i) -
        (∑ i : Fin (gridNu k σ p),
          ∫ u in uCell k σ p i,
            m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep (σ * u)
              ∂stdGauss) =
        ∑ i : Fin (gridNu k σ p),
          ∫ u in uCell k σ p i,
            (rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
              c_rep (σ * u)) ∂stdGauss := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hconst : uCellMass k σ p i * rStar i = ∫ _u in uCell k σ p i, rStar i ∂stdGauss := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]; rfl
      have hsub : uCell k σ p i ⊆ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) :=
        cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ i
      rw [hconst, ← integral_sub (integrableOn_const (hs := measure_ne_top _ _)) (hint.mono_set hsub)]
    have hsum1 :
        (∑ i : Fin (gridNu k σ p), (wRat k σ p i : ℝ) * rStar i) -
        (∑ i : Fin (gridNu k σ p), uCellMass k σ p i * rStar i) =
        ∑ i : Fin (gridNu k σ p), ((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  rw [hsplit]
  have h1 : |∑ i : Fin (gridNu k σ p), ((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i| <
      stageEta p / 8 := by
    have hP_pos : 0 < stageP k σ p + 1 := by linarith [stageP_nonneg (le_of_lt hk) σ p]
    have hle :
        |∑ i : Fin (gridNu k σ p), ((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i| ≤
          (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ))) * (stageP k σ p + 1) := by
      rw [Finset.sum_mul]
      calc |∑ i : Fin (gridNu k σ p), ((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i|
          ≤ ∑ i : Fin (gridNu k σ p), |((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ)) * (stageP k σ p + 1) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (wRat_le_uCellMass k σ p i))]
            exact mul_le_mul_of_nonneg_left
              (abs_bestRowScore_le_stageP_add_one (le_of_lt hk) (le_of_lt hσ) p r i)
              (sub_nonneg.mpr (wRat_le_uCellMass k σ p i))
    have hdef := sum_uCellMass_sub_wRat_lt (le_of_lt hk) σ p
    have hmul := mul_lt_mul_of_pos_right hdef hP_pos
    have hsimp : (stageEta p / (8 * (stageP k σ p + 1))) * (stageP k σ p + 1) = stageEta p / 8 := by
      field_simp [ne_of_gt hP_pos]
    linarith
  have h2 : |∑ i : Fin (gridNu k σ p),
      ∫ u in uCell k σ p i,
        (rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
          c_rep (σ * u)) ∂stdGauss| ≤ stageEta p / 2 := by
    calc |∑ i : Fin (gridNu k σ p),
            ∫ u in uCell k σ p i,
              (rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
                c_rep (σ * u)) ∂stdGauss|
        ≤ ∑ i : Fin (gridNu k σ p),
            |∫ u in uCell k σ p i,
              (rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
                c_rep (σ * u)) ∂stdGauss| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (gridNu k σ p), (stageEta p / 2) * uCellMass k σ p i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hnorm := norm_setIntegral_le_of_norm_le_const (s := uCell k σ p i)
            (measure_lt_top stdGauss _)
            (f := fun u => rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ)
              (stageT k σ p : ℝ) c_rep (σ * u))
            (C := stageEta p / 2)
            (fun u hu => by
              rw [Real.norm_eq_abs]
              exact abs_bestRowScore_sub_m_trunc_le (le_of_lt hk) (le_of_lt hσ) p r i hu)
          rw [Real.norm_eq_abs, Measure.real] at hnorm
          exact hnorm
      _ = (stageEta p / 2) * (∑ i : Fin (gridNu k σ p), uCellMass k σ p i) := by rw [← Finset.mul_sum]
      _ ≤ (stageEta p / 2) * 1 :=
          mul_le_mul_of_nonneg_left (sum_uCellMass_le_one k σ p) (by linarith [stageEta_pos p])
      _ = stageEta p / 2 := mul_one _
  have htri := abs_add_le
    (∑ i : Fin (gridNu k σ p), ((wRat k σ p i : ℝ) - uCellMass k σ p i) * rStar i)
    (∑ i : Fin (gridNu k σ p),
      ∫ u in uCell k σ p i,
        (rStar i - m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ)
          c_rep (σ * u)) ∂stdGauss)
  linarith

/-- **Section 2.4 Bound 1 (`tableScore_approx_M_val`)**:
For every code `c ∈ CodeCube` in rectangle `r`,
`|(tableScore k σ p r : ℝ) - M_val k σ (BParam σ) (HParam σ) c| ≤ 4 * stageEta p`. -/
theorem tableScore_approx_M_val {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    {r : RectIdx (stageM k σ p) (stageL k σ p)}
    (hr : inRect (stageM k σ p) (stageL k σ p) c r) :
    |(tableScore k σ p r : ℝ) - M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c| ≤ 4 * stageEta p := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have h1 := abs_tableScore_sub_M_trunc_lt hk hσ p r
  have h2 := abs_M_trunc_sub_lt_of_inRect hk hσ p hc hr
  have h3 := M_val_sub_M_trunc_lt_eta hk hσ p hc
  have h3_abs : |M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c -
      M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c| < stageEta p := by
    rw [abs_sub_comm, abs_of_nonneg h3.1]
    exact h3.2
  have h2_comm :
      |M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep -
        M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c| <
      stageEta p := by
    rw [abs_sub_comm]; exact h2
  have htri :
      |(tableScore k σ p r : ℝ) - M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c| ≤
        |(tableScore k σ p r : ℝ) -
          M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep| +
        |M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep -
          M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c| +
        |M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c -
          M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c| := by
    have hdecomp :
        (tableScore k σ p r : ℝ) - M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c =
        ((tableScore k σ p r : ℝ) -
          M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep) +
        ((M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep -
          M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c) +
        (M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c -
          M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c)) := by ring
    rw [hdecomp]
    have ha := abs_add_le
      ((tableScore k σ p r : ℝ) -
        M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep)
      ((M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep -
        M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c) +
      (M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c -
        M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c))
    have hb := abs_add_le
      (M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep -
        M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c)
      (M_trunc k σ (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c -
        M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c)
    linarith
  have hη : 0 < stageEta p := stageEta_pos p
  linarith

/-- **Section 2.4 Bound 2 (`witsCost_rowPolicy_le`)**:
The piecewise-constant row policy paired with the representative decoder is admissible and has
cost at most `(tableScore k σ p r : ℝ) + 3 * stageEta p`. -/
theorem witsCost_rowPolicy_le {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) :
    Admissible σ (rowPolicy k σ p r)
      (g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)) ∧
    witsCost k σ (rowPolicy k σ p r)
      (g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)) ≤
      (tableScore k σ p r : ℝ) + 3 * stageEta p := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hc_rep : c_rep ∈ CodeCube := repCode_mem_codeCube _ _ r
  set f := rowPolicy k σ p r
  have hf_meas : Measurable f := measurable_rowPolicy k σ p r
  have hf_in : ∀ u : ℝ, |u| ≤ (stageR k σ p : ℝ) → |f (σ * u)| ≤ (stageT k σ p : ℝ) := by
    intro u hu
    have hdiv : σ * u / σ = u := mul_div_cancel_left₀ u (ne_of_gt hσ)
    have hu_Icc : u ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) := abs_le.mp hu
    dsimp only [f]
    unfold rowPolicy
    simp only [hdiv, hu_Icc, ↓reduceIte]
    exact abs_le.mpr (tMid_mem_Icc k σ p _)
  have hf_out : ∀ u : ℝ, (stageR k σ p : ℝ) < |u| → f (σ * u) = 0 := by
    intro u hu
    have hdiv : σ * u / σ = u := mul_div_cancel_left₀ u (ne_of_gt hσ)
    have hnot : u ∉ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) := by
      rw [Set.mem_Icc, ← abs_le]; linarith
    dsimp only [f]
    unfold rowPolicy
    simp only [hdiv, hnot, ↓reduceIte]
  have htrunc := witsCost_sub_trunc_lt_eta hk hσ p hc_rep hf_meas hf_in hf_out
  refine ⟨htrunc.1, ?_⟩
  -- Split the truncated integral over u-cells
  have hint_Q : IntegrableOn
      (fun u : ℝ => Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) (f (σ * u)))
      (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ)) stdGauss := by
    have hm : Measurable (fun u : ℝ =>
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) (f (σ * u))) := by
      have hf1 : Measurable (fun u : ℝ => f (σ * u)) := hf_meas.comp (measurable_const.mul measurable_id)
      exact (measurable_const.mul ((hf1.sub (measurable_const.mul measurable_id)).pow_const 2)).add
        ((continuous_R_trunc_in_t (BParam_nonneg σ) _ _ hc_rep).measurable.comp hf1)
    refine (integrableOn_const (C := stageP k σ p) (hs := measure_ne_top _ _)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_of_nonneg (Q_trunc_nonneg (le_of_lt hk) _ _ _ c_rep _ _)]
    have ha := aBox_le (le_of_lt hk) (le_of_lt hσ) p (abs_le.mpr hu) (hf_in u (abs_le.mpr hu))
    have hR : R_trunc (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (f (σ * u)) ≤
        (stageW k σ p : ℝ) ^ 2 := by
      unfold R_trunc
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (s := Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ))
        (measure_lt_top stdGauss _)
        (f := fun v => (f (σ * u) - g_c (BParam σ : ℝ) (HParam σ : ℝ) c_rep (f (σ * u) + v)) ^ 2)
        (C := (stageW k σ p : ℝ) ^ 2)
        (fun v hv => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hBox_le k σ p r (hf_in u (abs_le.mpr hu)) (abs_le.mpr hv))
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)),
          Measure.real] at hnorm
      have hprob : (stdGauss (Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ))).toReal ≤ 1 := by
        rw [← sum_uCellMass_eq]; exact sum_uCellMass_le_one k σ p
      nlinarith [sq_nonneg (stageW k σ p : ℝ)]
    unfold Q_trunc
    unfold aBox at ha
    unfold stageP
    linarith
  have hint_eq := integral_Icc_eq_sum_uCell k σ p hint_Q
  set rStar : Fin (gridNu k σ p) → ℝ := fun i => (rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ)
  have hcell_le : ∀ i : Fin (gridNu k σ p),
      (∫ u in uCell k σ p i,
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) (f (σ * u)) ∂stdGauss) ≤
      uCellMass k σ p i * (rStar i + stageEta p / 2) := by
    intro i
    have hconst : uCellMass k σ p i * (rStar i + stageEta p / 2) =
        ∫ _u in uCell k σ p i, (rStar i + stageEta p / 2) ∂stdGauss := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]; rfl
    rw [hconst]
    refine setIntegral_mono_on
      (hint_Q.mono_set (cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ i))
      (integrableOn_const (hs := measure_ne_top _ _))
      (measurableSet_uCell k σ p i) (fun u hu => ?_)
    have hu_Icc : u ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) :=
      cellSet_subset_Icc (le_of_lt (stageR_pos_real k σ p)) _ i hu
    have hf_eq : f (σ * u) = tMid k σ p (bestRowIdx k σ p r i) := by
      dsimp only [f]
      unfold rowPolicy
      simp only [mul_div_cancel_left₀ u (ne_of_gt hσ), hu_Icc, ↓reduceIte]
      congr 2
      exact cellIdx_eq_of_mem_cellSet (stageR_pos_real k σ p) (gridNu k σ p) (gridNu_pos k σ p) hu
    rw [hf_eq]
    have hdt : |tMid k σ p (bestRowIdx k σ p r i) - tMid k σ p (bestRowIdx k σ p r i)| ≤
        stageRho k σ p / 2 := by
      simp only [sub_self, abs_zero]
      linarith [stageRho_pos k σ p]
    have herr := (abs_lt.mp (abs_rowScore_sub_Q_trunc_lt (le_of_lt hk) (le_of_lt hσ) p r i
      (bestRowIdx k σ p r i) hu (tMid_mem_Icc k σ p _) hdt)).1
    linarith
  have hsum_le :
      (∫ u in Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ),
        Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) (f (σ * u)) ∂stdGauss) ≤
      (tableScore k σ p r : ℝ) + 5 * stageEta p / 8 := by
    rw [hint_eq]
    have h1 : (∑ i : Fin (gridNu k σ p),
        ∫ u in uCell k σ p i,
          Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep (σ * u) (f (σ * u)) ∂stdGauss) ≤
        ∑ i : Fin (gridNu k σ p), uCellMass k σ p i * (rStar i + stageEta p / 2) :=
      Finset.sum_le_sum (fun i _ => hcell_le i)
    have htable : (tableScore k σ p r : ℝ) = ∑ i : Fin (gridNu k σ p), (wRat k σ p i : ℝ) * rStar i := by
      unfold tableScore; push_cast; rfl
    have hdecomp :
        (∑ i : Fin (gridNu k σ p), uCellMass k σ p i * (rStar i + stageEta p / 2)) =
        (tableScore k σ p r : ℝ) +
          (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ)) * rStar i) +
          (∑ i : Fin (gridNu k σ p), uCellMass k σ p i) * (stageEta p / 2) := by
      rw [htable, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hdef_le :
        (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ)) * rStar i) <
          stageEta p / 8 := by
      have hP_pos : 0 < stageP k σ p + 1 := by linarith [stageP_nonneg (le_of_lt hk) σ p]
      have hbound :
          (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ)) * rStar i) ≤
            (∑ i : Fin (gridNu k σ p), (uCellMass k σ p i - (wRat k σ p i : ℝ))) * (stageP k σ p + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hnn : 0 ≤ uCellMass k σ p i - (wRat k σ p i : ℝ) :=
          sub_nonneg.mpr (wRat_le_uCellMass k σ p i)
        have hr_le : rStar i ≤ stageP k σ p + 1 :=
          (abs_le.mp (abs_bestRowScore_le_stageP_add_one (le_of_lt hk) (le_of_lt hσ) p r i)).2
        exact mul_le_mul_of_nonneg_left hr_le hnn
      have hdef := sum_uCellMass_sub_wRat_lt (le_of_lt hk) σ p
      have hmul := mul_lt_mul_of_pos_right hdef hP_pos
      have hsimp : (stageEta p / (8 * (stageP k σ p + 1))) * (stageP k σ p + 1) = stageEta p / 8 := by
        field_simp [ne_of_gt hP_pos]
      linarith
    have hmass_le : (∑ i : Fin (gridNu k σ p), uCellMass k σ p i) * (stageEta p / 2) ≤
        stageEta p / 2 := by
      have := sum_uCellMass_le_one k σ p
      nlinarith [stageEta_pos p]
    linarith
  have hη : 0 < stageEta p := stageEta_pos p
  linarith [htrunc.2.2]

/-- **Section 2.4 Bound 3 (`rowPolicy_condLoss_le`)**:
For every `x : ℝ` with `|x| ≤ σ * R`, the selected row action has full conditional loss under
the representative code within `4 * stageEta p` of the conditional optimum `m_c`. -/
theorem rowPolicy_condLoss_le {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    (r : RectIdx (stageM k σ p) (stageL k σ p))
    {x : ℝ} (hx : |x| ≤ σ * (stageR k σ p : ℝ)) :
    Q_c k (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)
        x (rowPolicy k σ p r x) ≤
      m_c k (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r) x +
        4 * stageEta p := by
  set c_rep := repCode (stageM k σ p) (stageL k σ p) r
  have hc_rep : c_rep ∈ CodeCube := repCode_mem_codeCube _ _ r
  set u : ℝ := x / σ
  have hsu : σ * u = x := mul_div_cancel₀ x (ne_of_gt hσ)
  have hu_abs : |u| ≤ (stageR k σ p : ℝ) := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    linarith
  have hu_Icc : u ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) := abs_le.mp hu_abs
  set i := uCellIdx k σ p u
  have hu_cell : u ∈ uCell k σ p i :=
    mem_cellSet_cellIdx (stageR_pos_real k σ p) (gridNu k σ p) (gridNu_pos k σ p) hu_Icc
  have hrow_eq : rowPolicy k σ p r x = tMid k σ p (bestRowIdx k σ p r i) := by
    unfold rowPolicy
    have hu_mem : x / σ ∈ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) := hu_Icc
    simp only [hu_mem, ↓reduceIte]
    rfl
  have ht_Icc : rowPolicy k σ p r x ∈ Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ) := by
    rw [hrow_eq]; exact tMid_mem_Icc k σ p _
  -- Step 1: Q_c - Q_trunc = R_c - R_trunc < η
  have h1 : Q_c k (BParam σ : ℝ) (HParam σ : ℝ) c_rep x (rowPolicy k σ p r x) -
      Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep x (rowPolicy k σ p r x) <
      stageEta p := by
    have hR := (R_c_sub_R_trunc_le (B := (BParam σ : ℝ)) (R := (stageR k σ p : ℝ))
      (T := (stageT k σ p : ℝ)) (BParam_nonneg σ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (HParam σ : ℝ) hc_rep (abs_le.mpr ht_Icc)).2
    have htail := stageR_T_tail_lt_eta hk hσ p
    have hnn : 0 ≤ (3 * k * σ ^ 2 + 2 * DParam σ) * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) := by
      have := DParam_pos σ; positivity
    unfold Q_c condLoss Q_trunc
    linarith
  -- Step 2: Q_trunc (σ * u) (rowPolicy x) < rowScore i (bestRowIdx i) + η / 2
  have h2 : Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep x (rowPolicy k σ p r x) <
      (rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ) + stageEta p / 2 := by
    rw [hrow_eq, ← hsu]
    have hdt : |tMid k σ p (bestRowIdx k σ p r i) - tMid k σ p (bestRowIdx k σ p r i)| ≤
        stageRho k σ p / 2 := by
      simp only [sub_self, abs_zero]
      linarith [stageRho_pos k σ p]
    have herr := (abs_lt.mp (abs_rowScore_sub_Q_trunc_lt (le_of_lt hk) (le_of_lt hσ) p r i
      (bestRowIdx k σ p r i) hu_cell (tMid_mem_Icc k σ p _) hdt)).1
    linarith
  -- Step 3: rowScore i (bestRowIdx i) ≤ m_trunc c_rep x + η / 2
  have h3 : (rowScore k σ p r i (bestRowIdx k σ p r i) : ℝ) ≤
      m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep x +
        stageEta p / 2 := by
    rw [← hsu]
    have hdiff := (abs_le.mp (abs_bestRowScore_sub_m_trunc_le (le_of_lt hk) (le_of_lt hσ) p r i hu_cell)).2
    linarith
  -- Step 4: m_trunc c_rep x ≤ m_c c_rep x
  have h4 : m_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) (stageT k σ p : ℝ) c_rep x ≤
      m_c k (BParam σ : ℝ) (HParam σ : ℝ) c_rep x := by
    have hx_le : 2 * |x| + Real.sqrt ((8 + 2 * (BParam σ : ℝ) ^ 2) / k) ≤ (stageT k σ p : ℝ) := by
      have hTgt := stageT_gt hk hσ p
      have hD : 8 + 2 * (BParam σ : ℝ) ^ 2 = DParam σ := rfl
      rw [hD]; linarith
    rw [m_c_eq_sInf_Icc hk (BParam_nonneg σ) _ hc_rep x (stageT k σ p : ℝ) hx_le]
    unfold m_trunc
    have hKne : (Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ)).Nonempty :=
      ⟨0, by linarith [stageT_pos_real k σ p], le_of_lt (stageT_pos_real k σ p)⟩
    have hQt_bdd : BddBelow ((Q_trunc k (BParam σ : ℝ) (HParam σ : ℝ) (stageR k σ p : ℝ) c_rep x) ''
        Set.Icc (-(stageT k σ p : ℝ)) (stageT k σ p : ℝ)) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Q_trunc_nonneg (le_of_lt hk) _ _ _ c_rep x t⟩
    refine sInf_image_le_sInf_image hKne hQt_bdd (fun t ht => ?_)
    have hRdiff := (R_c_sub_R_trunc_le (B := (BParam σ : ℝ)) (R := (stageR k σ p : ℝ))
      (T := (stageT k σ p : ℝ)) (BParam_nonneg σ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (HParam σ : ℝ) hc_rep (abs_le.mpr ht)).1
    unfold Q_trunc Q_c condLoss
    linarith
  have hη : 0 < stageEta p := stageEta_pos p
  linarith

/-- Approximate minimizer action bound: if `k > 0`, `R ≥ 0`, `D ≥ 0`, and
`k(t - x)² + R(t) ≤ k x² + D`, then `|t| ≤ 2|x| + √(D / k)`. -/
private lemma condLoss_approx_minimizer_abs_le {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) {R : ℝ → ℝ}
    (hR0 : ∀ t, 0 ≤ R t) {x t : ℝ} (hle : condLoss k R x t ≤ k * x ^ 2 + D) :
    |t| ≤ 2 * |x| + Real.sqrt (D / k) := by
  unfold condLoss at hle
  have hRt : 0 ≤ R t := hR0 t
  have hsq_k : k * (t - x) ^ 2 ≤ k * x ^ 2 + D := by linarith
  have hsq : (t - x) ^ 2 ≤ x ^ 2 + D / k := by
    have h1 : (t - x) ^ 2 ≤ (k * x ^ 2 + D) / k := (le_div_iff₀ hk).mpr (by linarith)
    have h2 : (k * x ^ 2 + D) / k = x ^ 2 + D / k := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hk)]
    linarith
  have hsq_le : (t - x) ^ 2 ≤ (|x| + Real.sqrt (D / k)) ^ 2 := by
    have hdk : 0 ≤ D / k := div_nonneg hD (le_of_lt hk)
    have hsqrt_sq : (Real.sqrt (D / k)) ^ 2 = D / k := Real.sq_sqrt hdk
    have hcross : 0 ≤ 2 * |x| * Real.sqrt (D / k) := by positivity
    calc (t - x) ^ 2 ≤ x ^ 2 + D / k := hsq
      _ = |x| ^ 2 + (Real.sqrt (D / k)) ^ 2 := by rw [sq_abs, hsqrt_sq]
      _ ≤ (|x| + Real.sqrt (D / k)) ^ 2 := by nlinarith
  have hrhs_nn : 0 ≤ |x| + Real.sqrt (D / k) := by positivity
  have hsub : |t - x| ≤ |x| + Real.sqrt (D / k) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have htri : |t| ≤ |t - x| + |x| := by
    have : t = (t - x) + x := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  linarith

/-- **Uniform envelope for `rowPolicy` (`abs_rowPolicy_le`)**:
For all `x : ℝ` and `p ≥ 1`,
`|rowPolicy k σ p r x| ≤ 2 * |x| + √((DParam σ + 4) / k)`. -/
theorem abs_rowPolicy_le {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) {p : ℕ} (_hp : 1 ≤ p)
    (r : RectIdx (stageM k σ p) (stageL k σ p)) (x : ℝ) :
    |rowPolicy k σ p r x| ≤ 2 * |x| + Real.sqrt ((DParam σ + 4) / k) := by
  by_cases hx : |x| ≤ σ * (stageR k σ p : ℝ)
  · set c_rep := repCode (stageM k σ p) (stageL k σ p) r
    have hc_rep : c_rep ∈ CodeCube := repCode_mem_codeCube _ _ r
    have hcond := rowPolicy_condLoss_le hk hσ p r hx
    have hmc := m_c_le (le_of_lt hk) (BParam_nonneg σ) (HParam σ : ℝ) hc_rep x
    have h4η : 4 * stageEta p ≤ 4 := by
      unfold stageEta
      have hpow : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      linarith
    have hD : 8 + 2 * (BParam σ : ℝ) ^ 2 = DParam σ := rfl
    have hle : condLoss k (R_c (BParam σ : ℝ) (HParam σ : ℝ) c_rep) x (rowPolicy k σ p r x) ≤
        k * x ^ 2 + (DParam σ + 4) := by
      unfold Q_c at hcond
      linarith
    exact condLoss_approx_minimizer_abs_le hk (by linarith [DParam_pos σ])
      (R_c_nonneg (BParam σ : ℝ) (HParam σ : ℝ) c_rep) hle
  · have hnot : x / σ ∉ Set.Icc (-(stageR k σ p : ℝ)) (stageR k σ p : ℝ) := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
      linarith
    have h0 : rowPolicy k σ p r x = 0 := by
      unfold rowPolicy
      simp only [hnot, ↓reduceIte]
    rw [h0, abs_zero]
    positivity

end Witsenhausen

