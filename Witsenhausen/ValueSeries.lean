module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section


/-!
# Witsenhausen's Counterexample — Chapter 2: Value Series and Converging Controllers

Formalization of the core analytic and combinatorial theorems in Chapter 2 of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Posterior parametrization weights** (Sections 2.2–2.3):
   `weightD`, positivity, geometric Taylor tail bound for `j > m ≥ 64(S + 1)²`,
   entire convergence of `A_c(z) = ∑' j, weightD j * c j * z ^ j` on `ℝ`.
2. **Exact telescoping value series** (Theorem 2.1):
   absolute convergence of `∑' p, (v (p + 2) - v (p + 1))`, exact sum `JStar`,
   and explicit partial-sum error bound `2 ^ (-(N + 1))`.
3. **Lexicographic prefix stabilization** (Section 2.5):
   weakly nondecreasing bit-string sequences have at most `2 ^ h - 1` changes in the
   first `h` bits, every prefix stabilizes, and a limiting bit string `sStar` exists.
4. **Pointwise conditional minimizer monotonicity & action bound** (Section 2.2):
   strictly increasing inputs yield weakly increasing minimizers of `Q(x, t) = k(t - x)² + R(t)`,
   and every minimizer satisfies `|t - x| ≤ |x| + √(D / k)` and `|t| ≤ 2|x| + √(D / k)`.
5. **Certified action sandwich** (Section 2.7):
   any `8η`-approximate minimizer `a` at `x` satisfies `f(x - h) - 4h ≤ a ≤ f(x + h) + 4h`
   where `h = √(η / k)`.
-/

open Filter Topology

namespace Witsenhausen

/-! ### Section 1: Posterior parametrization weights (Sections 2.2 & 2.3) -/

/-- Parametrization weights `d_0 = 1`, `d_j = (4 / ⌈√j⌉)^j` for `j ≥ 1`. -/
noncomputable def weightD (j : ℕ) : ℝ :=
  if j = 0 then 1 else (4 / (Nat.ceil (Real.sqrt j) : ℝ)) ^ j

/-- Every weight `weightD j` is strictly positive. -/
theorem weightD_pos (j : ℕ) : 0 < weightD j := by
  unfold weightD
  split_ifs with hj
  · norm_num
  · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
    have hceil_pos : (0 : ℝ) < (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) :=
      lt_of_lt_of_le hsqrt_pos (Nat.le_ceil _)
    positivity

/-- Section 2.3 Taylor tail geometric bound:
for `S ≥ 0`, `m ≥ 64(S + 1)²`, and `j > m`, we have `d_j S^j ≤ 2^{-j}`. -/
theorem weightD_mul_pow_le {S : ℝ} (hS : 0 ≤ S) {m j : ℕ}
    (hm : 64 * (S + 1) ^ 2 ≤ (m : ℝ)) (hj : m < j) :
    weightD j * S ^ j ≤ (1 / 2 : ℝ) ^ j := by
  have hm_ge : (64 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (S + 1) ^ 2 := by nlinarith
    linarith
  have hj_ne : j ≠ 0 := by
    intro h0
    subst h0
    have : (m : ℝ) < 0 := by exact_mod_cast hj
    linarith
  unfold weightD
  simp only [hj_ne, ↓reduceIte]
  rw [← mul_pow]
  have hj_real : (64 * (S + 1) ^ 2 : ℝ) ≤ (j : ℝ) := by
    have : (m : ℝ) < (j : ℝ) := by exact_mod_cast hj
    linarith
  have hsq : (8 * S) ^ 2 ≤ (j : ℝ) := by nlinarith
  have hsqrt : 8 * S ≤ Real.sqrt (j : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 8 * S)]
    exact Real.sqrt_le_sqrt hsq
  have hceil_ge : 8 * S ≤ (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) :=
    le_trans hsqrt (Nat.le_ceil _)
  have hceil_pos : (0 : ℝ) < (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj_ne)
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hj_pos) (Nat.le_ceil _)
  have hbase_nonneg : 0 ≤ 4 / (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) * S := by positivity
  have hbase_le : 4 / (Nat.ceil (Real.sqrt (j : ℝ)) : ℝ) * S ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hceil_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact pow_le_pow_left₀ hbase_nonneg hbase_le j

/-- Entire absolute convergence of `j ↦ weightD j * |z|^j` for every `z : ℝ`. -/
theorem summable_weightD_mul_abs_pow (z : ℝ) :
    Summable (fun j : ℕ => weightD j * |z| ^ j) := by
  let S : ℝ := |z|
  let m : ℕ := Nat.ceil (64 * (S + 1) ^ 2)
  have hm : 64 * (S + 1) ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  refine Summable.of_norm_bounded_eventually (g := fun j : ℕ => (1 / 2 : ℝ) ^ j)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨m + 1, fun j hj => ?_⟩
  have hnn : 0 ≤ weightD j * |z| ^ j :=
    mul_nonneg (le_of_lt (weightD_pos j)) (pow_nonneg (abs_nonneg z) j)
  rw [Real.norm_of_nonneg hnn]
  exact weightD_mul_pow_le (abs_nonneg z) hm (Nat.lt_of_succ_le hj)

/-- Entire convergence of `j ↦ weightD j * c j * z^j` on `ℝ` for any code `c ∈ [-1, 1]^ℕ`. -/
theorem summable_weightD_mul_pow (c : ℕ → ℝ) (hc : ∀ j, |c j| ≤ 1) (z : ℝ) :
    Summable (fun j : ℕ => weightD j * c j * z ^ j) := by
  refine Summable.of_norm_bounded (summable_weightD_mul_abs_pow z) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weightD_pos j), abs_pow]
  have h1 : weightD j * |c j| ≤ weightD j * 1 :=
    mul_le_mul_of_nonneg_left (hc j) (le_of_lt (weightD_pos j))
  rw [mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg z) j)

/-- Analytic generating function `A_c(z) = ∑' j, d_j c_j z^j` of a code `c`. -/
noncomputable def A_c (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' j, weightD j * c j * z ^ j

/-! ### Section 2: Exact telescoping value series (Theorem 2.1) -/

/-- Helper: partial sum of the telescoping value series equals `v (N + 1)`. -/
lemma valueSeries_partial_sum (v : ℕ → ℝ) (N : ℕ) :
    v 1 + ∑ p ∈ Finset.range N, (v (p + 2) - v (p + 1)) = v (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

/-- Theorem 2.1 (absolute convergence): if `|v p - JStar| ≤ 2^(-p)` for `p ≥ 1`,
then `∑' p, |v (p + 2) - v (p + 1)|` converges. -/
theorem valueSeries_summable_abs {v : ℕ → ℝ} {JStar : ℝ}
    (hv : ∀ p, 1 ≤ p → |v p - JStar| ≤ (2 : ℝ) ^ (-(p : ℤ))) :
    Summable (fun p : ℕ => |v (p + 2) - v (p + 1)|) := by
  refine Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => ?_) summable_geometric_two
  have h1 : |v (p + 2) - JStar| ≤ (2 : ℝ) ^ (-((p + 2 : ℕ) : ℤ)) := hv (p + 2) (by omega)
  have h2 : |v (p + 1) - JStar| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ) : ℤ)) := hv (p + 1) (by omega)
  have htri : |v (p + 2) - v (p + 1)| ≤ |v (p + 2) - JStar| + |v (p + 1) - JStar| := by
    have : v (p + 2) - v (p + 1) = (v (p + 2) - JStar) - (v (p + 1) - JStar) := by ring
    rw [this]
    exact abs_sub _ _
  have hz1 : (2 : ℝ) ^ (-((p + 2 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (p + 2) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hz2 : (2 : ℝ) ^ (-((p + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (p + 1) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hsum : (1 / 2 : ℝ) ^ (p + 2) + (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ p := by
    have hpow : (1 / 2 : ℝ) ^ (p + 2) + (1 / 2 : ℝ) ^ (p + 1) =
        (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ p := by
      rw [pow_succ, pow_succ]
      ring
    rw [hpow]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
    linarith
  linarith

/-- Theorem 2.1 (explicit partial-sum tail bound):
`|JStar - (v 1 + ∑ p ∈ range N, (v (p + 2) - v (p + 1)))| ≤ 2^(-(N + 1))`. -/
theorem valueSeries_tail_bound {v : ℕ → ℝ} {JStar : ℝ}
    (hv : ∀ p, 1 ≤ p → |v p - JStar| ≤ (2 : ℝ) ^ (-(p : ℤ))) (N : ℕ) :
    |JStar - (v 1 + ∑ p ∈ Finset.range N, (v (p + 2) - v (p + 1)))| ≤
      (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) := by
  rw [valueSeries_partial_sum, abs_sub_comm]
  exact hv (N + 1) (by omega)

/-- Theorem 2.1 (exact value series):
`v 1 + ∑' p, (v (p + 2) - v (p + 1)) = JStar`. -/
theorem valueSeries_tsum_eq {v : ℕ → ℝ} {JStar : ℝ}
    (hv : ∀ p, 1 ≤ p → |v p - JStar| ≤ (2 : ℝ) ^ (-(p : ℤ))) :
    v 1 + ∑' p : ℕ, (v (p + 2) - v (p + 1)) = JStar := by
  have hs_abs : Summable (fun p : ℕ => ‖v (p + 2) - v (p + 1)‖) := by
    simpa [Real.norm_eq_abs] using valueSeries_summable_abs hv
  have hs : Summable (fun p : ℕ => v (p + 2) - v (p + 1)) := hs_abs.of_norm
  have htend_tsum : Tendsto (fun N => ∑ p ∈ Finset.range N, (v (p + 2) - v (p + 1)))
      atTop (𝓝 (∑' p : ℕ, (v (p + 2) - v (p + 1)))) :=
    hs.hasSum.tendsto_sum_nat
  have htend_target : Tendsto (fun N => ∑ p ∈ Finset.range N, (v (p + 2) - v (p + 1)))
      atTop (𝓝 (JStar - v 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N₀, hN₀⟩ := hpow ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have h1 : (∑ p ∈ Finset.range N, (v (p + 2) - v (p + 1))) - (JStar - v 1) =
        -((JStar - (v 1 + ∑ p ∈ Finset.range N, (v (p + 2) - v (p + 1))))) := by ring
    rw [h1, abs_neg]
    have htail := valueSeries_tail_bound hv N
    have hz : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (N + 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hle : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N := by
      rw [pow_succ]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hlt : (1 / 2 : ℝ) ^ N < ε := by
      have := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ N)] at this
      exact this
    linarith
  have heq : (∑' p : ℕ, (v (p + 2) - v (p + 1))) = JStar - v 1 :=
    tendsto_nhds_unique htend_tsum htend_target
  linarith

/-! ### Section 3: Lexicographic prefix stabilization (Section 2.5) -/

/-- Big-endian integer value of the first `h` bits of a binary string `s : ℕ → Bool`.
Matches lexicographic order on `Fin h → Bool`. -/
def prefixVal (h : ℕ) (s : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range h, if s i then 2 ^ (h - 1 - i) else 0

lemma prefixVal_zero (s : ℕ → Bool) : prefixVal 0 s = 0 := by
  simp [prefixVal]

lemma prefixVal_succ (h : ℕ) (s : ℕ → Bool) :
    prefixVal (h + 1) s = 2 * prefixVal h s + if s h then 1 else 0 := by
  unfold prefixVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < h := Finset.mem_range.mp hi
    cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    have hexp : h + 1 - 1 - i = (h - 1 - i) + 1 := by omega
    rw [hexp, pow_succ']
  · simp

lemma prefixVal_lt (h : ℕ) (s : ℕ → Bool) : prefixVal h s < 2 ^ h := by
  induction h with
  | zero => simp [prefixVal_zero]
  | succ h ih =>
    rw [prefixVal_succ, pow_succ']
    cases s h <;> simp <;> omega

lemma prefixVal_eq_iff (h : ℕ) (s₁ s₂ : ℕ → Bool) :
    prefixVal h s₁ = prefixVal h s₂ ↔ ∀ i < h, s₁ i = s₂ i := by
  induction h with
  | zero =>
    simp [prefixVal_zero]
  | succ h ih =>
    rw [prefixVal_succ, prefixVal_succ]
    constructor
    · intro heq i hi
      have hbit : (if s₁ h then 1 else 0) = (if s₂ h then 1 else 0) := by
        cases h1 : s₁ h <;> cases h2 : s₂ h <;> simp [h1, h2] at heq ⊢ <;> omega
      have hsh : s₁ h = s₂ h := by
        cases h1 : s₁ h <;> cases h2 : s₂ h <;> simp [h1, h2] at hbit ⊢
      have hprev : prefixVal h s₁ = prefixVal h s₂ := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact ih.mp hprev i hilt
      · exact hsh
    · intro hall
      have hprev : prefixVal h s₁ = prefixVal h s₂ :=
        ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      have hsh : s₁ h = s₂ h := hall h (Nat.lt_succ_self h)
      rw [hprev, hsh]

lemma prefixVal_mono_of_step {s : ℕ → (ℕ → Bool)}
    (hs : ∀ n h, prefixVal h (s n) ≤ prefixVal h (s (n + 1))) (h : ℕ) :
    Monotone (fun n => prefixVal h (s n)) :=
  monotone_nat_of_le_succ (fun n => hs n h)

/-- Section 2.5 (bounded fluctuations): if `s` is weakly nondecreasing in lexicographic order,
then for every prefix length `h`, the set of steps where the `h`-bit prefix changes is finite
and has cardinality at most `2^h - 1`. -/
theorem lex_prefix_changes_finite_and_card_le {s : ℕ → (ℕ → Bool)}
    (hs : ∀ n h, prefixVal h (s n) ≤ prefixVal h (s (n + 1))) (h : ℕ) :
    let S : Set ℕ := { n | prefixVal h (s n) ≠ prefixVal h (s (n + 1)) }
    S.Finite ∧ S.ncard ≤ 2 ^ h - 1 := by
  intro S
  have hmono := prefixVal_mono_of_step hs h
  let f : ℕ → ℕ := fun n => prefixVal h (s (n + 1))
  let T : Set ℕ := (Finset.Ico 1 (2 ^ h) : Set ℕ)
  have hmaps : Set.MapsTo f S T := by
    intro n hn
    have hlt : prefixVal h (s n) < prefixVal h (s (n + 1)) :=
      lt_of_le_of_ne (hs n h) hn
    simp only [T, Finset.coe_Ico, Set.mem_Ico, f]
    exact ⟨by omega, prefixVal_lt h (s (n + 1))⟩
  have hinj : Set.InjOn f S := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : prefixVal h (s (n₁ + 1)) ≤ prefixVal h (s n₂) := hmono (Nat.succ_le_of_lt hlt)
      have hstrict : prefixVal h (s n₂) < prefixVal h (s (n₂ + 1)) :=
        lt_of_le_of_ne (hs n₂ h) hn₂
      exact ne_of_lt (lt_of_le_of_lt hle hstrict) hfeq
    · have hle : prefixVal h (s (n₂ + 1)) ≤ prefixVal h (s n₁) := hmono (Nat.succ_le_of_lt hgt)
      have hstrict : prefixVal h (s n₁) < prefixVal h (s (n₁ + 1)) :=
        lt_of_le_of_ne (hs n₁ h) hn₁
      exact ne_of_gt (lt_of_le_of_lt hle hstrict) hfeq
  have hTfin : T.Finite := Finset.finite_toSet _
  have hSfin : S.Finite := (hTfin.subset hmaps.image_subset).of_finite_image hinj
  refine ⟨hSfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hSfin]
  have hcard_le : hSfin.toFinset.card ≤ (Finset.Ico 1 (2 ^ h)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro n hn
      have hnS : n ∈ S := hSfin.mem_toFinset.mp hn
      simpa [T] using hmaps hnS
    · intro n₁ hn₁ n₂ hn₂ hfeq
      exact hinj (hSfin.mem_toFinset.mp hn₁) (hSfin.mem_toFinset.mp hn₂) hfeq
  simpa [Nat.card_Ico] using hcard_le

/-- Section 2.5 (prefix stabilization): every `h`-bit prefix of a lexicographically
weakly nondecreasing sequence of bit strings eventually stabilizes. -/
theorem lex_prefix_stabilizes {s : ℕ → (ℕ → Bool)}
    (hs : ∀ n h, prefixVal h (s n) ≤ prefixVal h (s (n + 1))) (h : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i < h, s n i = s N i := by
  have hfin : ({ n | prefixVal h (s n) ≠ prefixVal h (s (n + 1)) } : Set ℕ).Finite :=
    (lex_prefix_changes_finite_and_card_le hs h).1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, prefixVal h (s n) = prefixVal h (s (n + 1)) := by
    by_cases hemp : ({ n | prefixVal h (s n) ≠ prefixVal h (s (n + 1)) } : Set ℕ).Nonempty
    · let F : Finset ℕ := hfin.toFinset
      have hFne : F.Nonempty := by
        rcases hemp with ⟨n, hn⟩
        exact ⟨n, hfin.mem_toFinset.mpr hn⟩
      refine ⟨F.max' hFne + 1, fun n hn => ?_⟩
      by_contra hne
      have hmem : n ∈ F := hfin.mem_toFinset.mpr hne
      have hle : n ≤ F.max' hFne := Finset.le_max' F n hmem
      omega
    · refine ⟨0, fun n _ => ?_⟩
      by_contra hne
      exact hemp ⟨n, hne⟩
  refine ⟨N, fun n hn => ?_⟩
  have hval : prefixVal h (s n) = prefixVal h (s N) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : prefixVal h (s (N + k)) = prefixVal h (s (N + k + 1)) :=
        hN (N + k) (by omega)
      rw [← Nat.add_assoc, ← hstep, ih (by omega)]
  exact (prefixVal_eq_iff h (s n) (s N)).mp hval

/-- Section 2.5 (existence of limiting string): a lexicographically weakly nondecreasing
sequence of bit strings converges prefix-wise to a limit bit string `sStar : ℕ → Bool`. -/
theorem lex_exists_limit {s : ℕ → (ℕ → Bool)}
    (hs : ∀ n h, prefixVal h (s n) ≤ prefixVal h (s (n + 1))) :
    ∃ sStar : ℕ → Bool, ∀ h : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i < h, s n i = sStar i := by
  choose N_of hN_of using fun h => lex_prefix_stabilizes hs h
  refine ⟨fun i => s (N_of (i + 1)) i, fun h => ⟨N_of h, fun n hn i hi => ?_⟩⟩
  let M : ℕ := max (N_of h) (N_of (i + 1))
  have h1 : s n i = s (N_of h) i := hN_of h n hn i hi
  have h2 : s M i = s (N_of h) i := hN_of h M (le_max_left _ _) i hi
  have h3 : s M i = s (N_of (i + 1)) i :=
    hN_of (i + 1) M (le_max_right _ _) i (Nat.lt_succ_self i)
  rw [h1, ← h2, h3]

/-! ### Section 4: Pointwise conditional minimizer monotonicity & action bound (Section 2.2) -/

/-- Pointwise conditional loss `Q(x, t) = k(t - x)² + R(t)`. -/
def condLoss (k : ℝ) (R : ℝ → ℝ) (x t : ℝ) : ℝ :=
  k * (t - x) ^ 2 + R t

/-- Section 2.2 (monotonicity of minimizers):
for `k > 0`, if `t₁` minimizes `Q(x₁, ·)` and `t₂` minimizes `Q(x₂, ·)` with `x₁ < x₂`,
then `t₁ ≤ t₂`. -/
theorem minimizer_mono {k : ℝ} (hk : 0 < k) {R : ℝ → ℝ} {x₁ x₂ t₁ t₂ : ℝ}
    (h1 : IsMinOn (condLoss k R x₁) Set.univ t₁)
    (h2 : IsMinOn (condLoss k R x₂) Set.univ t₂)
    (hx : x₁ < x₂) : t₁ ≤ t₂ := by
  have hm1 : k * (t₁ - x₁) ^ 2 + R t₁ ≤ k * (t₂ - x₁) ^ 2 + R t₂ := h1 (Set.mem_univ t₂)
  have hm2 : k * (t₂ - x₂) ^ 2 + R t₂ ≤ k * (t₁ - x₂) ^ 2 + R t₁ := h2 (Set.mem_univ t₁)
  have hdiff : 0 ≤ 2 * k * (x₂ - x₁) * (t₂ - t₁) := by nlinarith
  have hpos : 0 < 2 * k * (x₂ - x₁) := by nlinarith
  nlinarith

/-- Section 2.2 (displacement bound):
if `k > 0`, `R ≥ 0`, `R 0 ≤ D` (`D ≥ 0`), and `t` minimizes `Q(x, ·)`,
then `|t - x| ≤ |x| + √(D / k)`. -/
theorem minimizer_sub_abs_le {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) {R : ℝ → ℝ}
    (hR0 : ∀ t, 0 ≤ R t) (hRD : R 0 ≤ D) {x t : ℝ}
    (hmin : IsMinOn (condLoss k R x) Set.univ t) :
    |t - x| ≤ |x| + Real.sqrt (D / k) := by
  have hm0 : k * (t - x) ^ 2 + R t ≤ k * (0 - x) ^ 2 + R 0 := hmin (Set.mem_univ 0)
  have hRt : 0 ≤ R t := hR0 t
  have hsq_k : k * (t - x) ^ 2 ≤ k * x ^ 2 + D := by nlinarith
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
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Section 2.2 (action bound):
if `k > 0`, `R ≥ 0`, `R 0 ≤ D` (`D ≥ 0`), and `t` minimizes `Q(x, ·)`,
then `|t| ≤ 2|x| + √(D / k)`. -/
theorem minimizer_abs_le {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) {R : ℝ → ℝ}
    (hR0 : ∀ t, 0 ≤ R t) (hRD : R 0 ≤ D) {x t : ℝ}
    (hmin : IsMinOn (condLoss k R x) Set.univ t) :
    |t| ≤ 2 * |x| + Real.sqrt (D / k) := by
  have hsub := minimizer_sub_abs_le hk hD hR0 hRD hmin
  have htri : |t| ≤ |t - x| + |x| := by
    have : t = (t - x) + x := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  linarith

/-! ### Section 5: Certified action sandwich (Section 2.7) -/

/-- Section 2.7 (certified action sandwich):
for `k > 0`, `η > 0`, `h = √(η / k)`, if `f` selects a global minimizer of `Q(y, ·)` for every `y`,
and `a` is an `8η`-approximate minimizer at `x`, then `f(x - h) - 4h ≤ a ≤ f(x + h) + 4h`. -/
theorem certified_action_sandwich {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {R f : ℝ → ℝ}
    (hf : ∀ y, IsMinOn (condLoss k R y) Set.univ (f y)) {x a : ℝ}
    (ha : condLoss k R x a ≤ condLoss k R x (f x) + 8 * η) :
    let h := Real.sqrt (η / k)
    f (x - h) - 4 * h ≤ a ∧ a ≤ f (x + h) + 4 * h := by
  intro h
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (div_pos hη hk)
  have hkh2 : k * h ^ 2 = η := by
    have hsq : h ^ 2 = η / k := Real.sq_sqrt (le_of_lt (div_pos hη hk))
    rw [hsq, mul_div_cancel₀ _ (ne_of_gt hk)]
  constructor
  · -- Lower bound: f(x - h) - 4h ≤ a
    have hopt_l : k * (f (x - h) - (x - h)) ^ 2 + R (f (x - h)) ≤
        k * (a - (x - h)) ^ 2 + R a := hf (x - h) (Set.mem_univ a)
    have hopt_x : condLoss k R x (f x) ≤ condLoss k R x (f (x - h)) :=
      hf x (Set.mem_univ (f (x - h)))
    have ha_l : k * (a - x) ^ 2 + R a ≤
        k * (f (x - h) - x) ^ 2 + R (f (x - h)) + 8 * η := by
      unfold condLoss at ha hopt_x
      linarith
    have hdiff : 2 * k * h * (f (x - h) - a) ≤ 8 * η := by nlinarith
    have hkh_pos : 0 < 2 * k * h := by positivity
    nlinarith
  · -- Upper bound: a ≤ f(x + h) + 4h
    have hopt_r : k * (f (x + h) - (x + h)) ^ 2 + R (f (x + h)) ≤
        k * (a - (x + h)) ^ 2 + R a := hf (x + h) (Set.mem_univ a)
    have hopt_x : condLoss k R x (f x) ≤ condLoss k R x (f (x + h)) :=
      hf x (Set.mem_univ (f (x + h)))
    have ha_r : k * (a - x) ^ 2 + R a ≤
        k * (f (x + h) - x) ^ 2 + R (f (x + h)) + 8 * η := by
      unfold condLoss at ha hopt_x
      linarith
    have hdiff : 2 * k * h * (a - f (x + h)) ≤ 8 * η := by nlinarith
    have hkh_pos : 0 < 2 * k * h := by positivity
    nlinarith

end Witsenhausen
