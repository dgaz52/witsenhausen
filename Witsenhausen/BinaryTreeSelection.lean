module

public import Witsenhausen.ValueSeries
public import Witsenhausen.Compactness
public import Mathlib.Data.Nat.Pairing

@[expose] public section


/-!
# Witsenhausen's Counterexample — Section 2.5: Binary-Tree Bit Encoding and Lexicographic Selection

Formalization of Chapter 2, Section 2.5 (*Selecting a single optimum*) of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Binary expansion of `[-1, 1]`**:
   - `bitsToReal`, `bitsToReal_mem_Icc`, `exists_bitsToReal`
   - `dyadicMidpoint`, `abs_bitsToReal_sub_trunc`, `abs_bitsToReal_sub_le_of_prefix_eq`
   - `continuous_bitsToReal` (prefix stabilization implies convergence in `ℝ`)
2. **Diagonal pairing between `ℕ → Bool` and `CodeCube = [-1, 1]^ℕ`**:
   - `bitAt`, `stringToCode`, `stringToCode_mem_codeCube`, `exists_stringToCode`
   - `tendsto_stringToCode_of_prefix_stabilizes`
   - `stageRepCode`, `stageRepCode_mem_codeCube`, `tendsto_stageRepCode_of_prefix_stabilizes`
3. **Cumulative finite-prefix binary tree and lexicographic selection**:
   - `maxH`, `CumPass`, `natToBits`, `lexSelectVal`, `lexSelect`
   - `lexSelect_mem_cumPass`, `lexSelect_mono`
   - `lexSelect_converges_to_passing_path` (headline theorem: prefix stabilization, passing every
     finite test, and coordinatewise convergence in `CodeCube`)
   - `binaryTree_optimal_iff` and `lexSelect_limit_optimal`
-/

open Filter Topology

namespace Witsenhausen

/-! ### Section 1: Binary expansion of `[-1, 1]` -/

/-- Binary expansion map from `ℕ → Bool` into `[-1, 1]`:
`bitsToReal b = -1 + 2 * ∑' r, if b r then 2^(-(r + 1)) else 0`. -/
noncomputable def bitsToReal (b : ℕ → Bool) : ℝ :=
  -1 + 2 * ∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0

lemma two_zpow_neg_succ (r : ℕ) :
    (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (r + 1) := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

lemma two_zpow_neg_nat (l : ℕ) :
    (2 : ℝ) ^ (-(l : ℤ)) = (1 / 2 : ℝ) ^ l := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

lemma summable_two_zpow_neg_succ :
    Summable (fun r : ℕ => (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := by
  have heq : (fun r : ℕ => (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) =
      fun r : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    ext r
    rw [two_zpow_neg_succ, pow_succ']
  rw [heq]
  exact summable_geometric_two.mul_left (1 / 2 : ℝ)

lemma tsum_two_zpow_neg_succ :
    (∑' r : ℕ, (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) = 1 := by
  have heq : (fun r : ℕ => (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) =
      fun r : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    ext r
    rw [two_zpow_neg_succ, pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_two]
  norm_num

lemma summable_bitsTerm (b : ℕ → Bool) :
    Summable (fun r : ℕ => if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) := by
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) summable_two_zpow_neg_succ
  · split_ifs
    · rw [two_zpow_neg_succ]; positivity
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · rw [two_zpow_neg_succ]; positivity

/-- Every bit string maps into `[-1, 1]`. -/
theorem bitsToReal_mem_Icc (b : ℕ → Bool) : bitsToReal b ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold bitsToReal
  have hnonneg : 0 ≤ ∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0 := by
    refine tsum_nonneg (fun r => ?_)
    split_ifs
    · rw [two_zpow_neg_succ]; positivity
    · exact le_rfl
  have hle_one : (∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) ≤ 1 := by
    rw [← tsum_two_zpow_neg_succ]
    refine (summable_bitsTerm b).tsum_le_tsum (fun r => ?_) summable_two_zpow_neg_succ
    split_ifs
    · exact le_rfl
    · rw [two_zpow_neg_succ]; positivity
  constructor <;> linarith

section GreedyBinary

open Classical in
/-- Remainder after extracting the first `n` greedy binary digits of `y ∈ [0, 1]`. -/
noncomputable def greedyRem (y : ℝ) : ℕ → ℝ
  | 0 => y
  | r + 1 =>
    let prev := greedyRem y r
    if (1 / 2 : ℝ) ^ (r + 1) ≤ prev then prev - (1 / 2 : ℝ) ^ (r + 1) else prev

open Classical in
/-- The `r`-th greedy binary digit of `y ∈ [0, 1]`. -/
noncomputable def greedyBit (y : ℝ) (r : ℕ) : Bool :=
  if (1 / 2 : ℝ) ^ (r + 1) ≤ greedyRem y r then true else false

private lemma greedyRem_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    0 ≤ greedyRem y n ∧ greedyRem y n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simpa [greedyRem] using And.intro hy0 hy1
  | succ r ih =>
    simp only [greedyRem]
    split_ifs with h
    · constructor
      · linarith
      · have hpow : (1 / 2 : ℝ) ^ r - (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ (r + 1) := by
          rw [pow_succ]; ring
        linarith
    · push Not at h
      exact ⟨ih.1, le_of_lt h⟩

private lemma greedy_partial_sum (y : ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range n,
      if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) + greedyRem y n = y := by
  induction n with
  | zero =>
    simp [greedyRem]
  | succ r ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        (if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) + greedyRem y (r + 1) =
          greedyRem y r := by
      by_cases h : (1 / 2 : ℝ) ^ (r + 1) ≤ greedyRem y r
      · simp only [greedyBit, greedyRem, two_zpow_neg_succ, h, ↓reduceIte]
        ring
      · simp only [greedyBit, greedyRem, h, ↓reduceIte, Bool.false_eq_true]
        ring
    rw [hstep, ih]

end GreedyBinary

/-- Surjectivity of `bitsToReal` onto `[-1, 1]` via greedy binary expansion. -/
theorem exists_bitsToReal : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ b : ℕ → Bool, bitsToReal b = x := by
  intro x hx
  let y : ℝ := (x + 1) / 2
  have hy0 : 0 ≤ y := by dsimp [y]; linarith [hx.1]
  have hy1 : y ≤ 1 := by dsimp [y]; linarith [hx.2]
  refine ⟨greedyBit y, ?_⟩
  have hsum :
      (∑' r : ℕ, if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) = y := by
    have ht1 : Tendsto
        (fun n => ∑ r ∈ Finset.range n,
          if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0)
        atTop (𝓝 (∑' r : ℕ, if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0)) :=
      (summable_bitsTerm (greedyBit y)).hasSum.tendsto_sum_nat
    have hrem_zero : Tendsto (greedyRem y) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (greedyRem_bounds hy0 hy1 n).1)
        (fun n => (greedyRem_bounds hy0 hy1 n).2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have ht2 : Tendsto
        (fun n => ∑ r ∈ Finset.range n,
          if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0)
        atTop (𝓝 y) := by
      have heq : (fun n => ∑ r ∈ Finset.range n,
            if greedyBit y r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) =
          fun n => y - greedyRem y n := by
        ext n
        linarith [greedy_partial_sum y n]
      rw [heq]
      simpa using tendsto_const_nhds.sub hrem_zero
    exact tendsto_nhds_unique ht1 ht2
  unfold bitsToReal
  rw [hsum]
  dsimp [y]
  ring

/-- Dyadic midpoint representative associated to the first `l` bits of `b : ℕ → Bool`. -/
noncomputable def dyadicMidpoint (l : ℕ) (b : ℕ → Bool) : ℝ :=
  -1 + (2 * (prefixVal l b : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ))

private lemma two_mul_partial_bits_eq (l : ℕ) (b : ℕ → Bool) :
    2 * (∑ r ∈ Finset.range l, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) =
      2 * (prefixVal l b : ℝ) * (2 : ℝ) ^ (-(l : ℤ)) := by
  unfold prefixVal
  rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < l := Finset.mem_range.mp hr
  cases b r
  · simp
  · simp only [↓reduceIte, two_zpow_neg_succ, two_zpow_neg_nat, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (l - 1 - r) * (1 / 2 : ℝ) ^ l = (1 / 2 : ℝ) ^ (r + 1) := by
      have h1 : l = (l - 1 - r) + (r + 1) := by omega
      conv_lhs => arg 2; rw [h1, pow_add]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [mul_assoc, hpow]

/-- Truncation error bound in terms of `dyadicMidpoint`:
`bitsToReal b` lies within `2^(-l)` of `dyadicMidpoint l b`. -/
theorem abs_bitsToReal_sub_dyadicMidpoint (l : ℕ) (b : ℕ → Bool) :
    |bitsToReal b - dyadicMidpoint l b| ≤ (2 : ℝ) ^ (-(l : ℤ)) := by
  have hsplit := (summable_bitsTerm b).sum_add_tsum_nat_add l
  set tail : ℝ := ∑' r : ℕ, if b (r + l) then (2 : ℝ) ^ (-((r + l + 1 : ℕ) : ℤ)) else 0
  have hdiff : bitsToReal b - dyadicMidpoint l b = 2 * tail - (2 : ℝ) ^ (-(l : ℤ)) := by
    unfold bitsToReal dyadicMidpoint
    rw [← hsplit, mul_add, two_mul_partial_bits_eq]
    ring
  have htail_nn : 0 ≤ tail := by
    refine tsum_nonneg (fun r => ?_)
    split_ifs
    · rw [two_zpow_neg_succ]; positivity
    · exact le_rfl
  have htail_le : tail ≤ (2 : ℝ) ^ (-(l : ℤ)) := by
    have hs_tail : Summable (fun r : ℕ =>
        if b (r + l) then (2 : ℝ) ^ (-((r + l + 1 : ℕ) : ℤ)) else 0) :=
      (summable_bitsTerm b).comp_injective (add_left_injective l)
    have hs_dom : Summable (fun r : ℕ => (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) :=
      summable_two_zpow_neg_succ.mul_left _
    have hle : tail ≤ ∑' r : ℕ, (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      refine hs_tail.tsum_le_tsum (fun r => ?_) hs_dom
      have hpow : (2 : ℝ) ^ (-((r + l + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
        rw [two_zpow_neg_succ, two_zpow_neg_nat, two_zpow_neg_succ]
        have hexp : r + l + 1 = l + (r + 1) := by omega
        rw [hexp, pow_add]
      split_ifs
      · exact le_of_eq hpow
      · rw [two_zpow_neg_nat, two_zpow_neg_succ]; positivity
    rw [tsum_mul_left, tsum_two_zpow_neg_succ, mul_one] at hle
    exact hle
  rw [hdiff, abs_le]
  constructor <;> linarith

/-- Truncation error bound: `bitsToReal b` lies within `2^(-l)` of the `l`-bit dyadic midpoint. -/
theorem abs_bitsToReal_sub_trunc (l : ℕ) (b : ℕ → Bool) :
    let idx : ℕ := ∑ r ∈ Finset.range l, if b r then 2 ^ (l - 1 - r) else 0
    |bitsToReal b - (-1 + (2 * (idx : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ)))| ≤ (2 : ℝ) ^ (-(l : ℤ)) :=
  abs_bitsToReal_sub_dyadicMidpoint l b

/-- Two bit strings agreeing on their first `l` bits have real values within `2 * 2^(-l)`. -/
theorem abs_bitsToReal_sub_le_of_prefix_eq (l : ℕ) {b₁ b₂ : ℕ → Bool}
    (h : ∀ i < l, b₁ i = b₂ i) :
    |bitsToReal b₁ - bitsToReal b₂| ≤ 2 * (2 : ℝ) ^ (-(l : ℤ)) := by
  have hmid : dyadicMidpoint l b₁ = dyadicMidpoint l b₂ := by
    unfold dyadicMidpoint
    rw [(prefixVal_eq_iff l b₁ b₂).mpr h]
  have h1 : |bitsToReal b₁ - dyadicMidpoint l b₁| ≤ (2 : ℝ) ^ (-(l : ℤ)) :=
    abs_bitsToReal_sub_dyadicMidpoint l b₁
  have h2 : |bitsToReal b₂ - dyadicMidpoint l b₂| ≤ (2 : ℝ) ^ (-(l : ℤ)) :=
    abs_bitsToReal_sub_dyadicMidpoint l b₂
  rw [← hmid] at h2
  have htri : |bitsToReal b₁ - bitsToReal b₂| ≤
      |bitsToReal b₁ - dyadicMidpoint l b₁| + |bitsToReal b₂ - dyadicMidpoint l b₁| := by
    have : bitsToReal b₁ - bitsToReal b₂ =
        (bitsToReal b₁ - dyadicMidpoint l b₁) - (bitsToReal b₂ - dyadicMidpoint l b₁) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

/-- Continuity of `bitsToReal` under prefix stabilization. -/
theorem continuous_bitsToReal {b_n : ℕ → (ℕ → Bool)} {bStar : ℕ → Bool}
    (hstab : ∀ h : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i < h, b_n n i = bStar i) :
    Tendsto (fun n => bitsToReal (b_n n)) atTop (𝓝 (bitsToReal bStar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨l, hl⟩ := hpow (ε / 2) (by linarith)
  have hl_bound : (1 / 2 : ℝ) ^ l < ε / 2 := by
    have := hl l le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ l)] at this
    exact this
  obtain ⟨N, hN⟩ := hstab l
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hdist := abs_bitsToReal_sub_le_of_prefix_eq l (hN n hn)
  rw [two_zpow_neg_nat] at hdist
  linarith

/-! ### Section 2: Diagonal pairing between `ℕ → Bool` and `CodeCube` -/

/-- Extract the `r`-th bit of the `j`-th coordinate from an infinite bit string via `Nat.pair`. -/
def bitAt (s : ℕ → Bool) (j r : ℕ) : Bool :=
  s (Nat.pair j r)

/-- Decode an infinite bit string `s : ℕ → Bool` into a code `c : ℕ → ℝ` in `CodeCube`. -/
noncomputable def stringToCode (s : ℕ → Bool) (j : ℕ) : ℝ :=
  bitsToReal (bitAt s j)

/-- Every decoded bit string lies in `CodeCube = [-1, 1]^ℕ`. -/
theorem stringToCode_mem_codeCube (s : ℕ → Bool) : stringToCode s ∈ CodeCube :=
  fun j _ => bitsToReal_mem_Icc (bitAt s j)

/-- Every code in `CodeCube` is represented by at least one infinite bit string. -/
theorem exists_stringToCode : ∀ c ∈ CodeCube, ∃ s : ℕ → Bool, stringToCode s = c := by
  intro c hc
  choose b hb using fun j : ℕ => exists_bitsToReal (c j) (hc j (Set.mem_univ j))
  refine ⟨fun k => b (Nat.unpair k).1 (Nat.unpair k).2, ?_⟩
  ext j
  unfold stringToCode bitAt
  have hbit : (fun r => b (Nat.unpair (Nat.pair j r)).1 (Nat.unpair (Nat.pair j r)).2) = b j := by
    ext r
    simp [Nat.unpair_pair]
  rw [hbit, hb j]

/-- Prefix stabilization of bit strings implies coordinatewise convergence in `CodeCube`. -/
theorem tendsto_stringToCode_of_prefix_stabilizes {s_n : ℕ → (ℕ → Bool)} {sStar : ℕ → Bool}
    (hstab : ∀ h : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i < h, s_n n i = sStar i) :
    Tendsto (fun n => stringToCode (s_n n)) atTop (𝓝 (stringToCode sStar)) := by
  rw [tendsto_pi_nhds]
  intro j
  refine continuous_bitsToReal (b_n := fun n => bitAt (s_n n) j) (bStar := bitAt sStar j) ?_
  intro h
  let H : ℕ := (Finset.range h).sup (fun r => Nat.pair j r) + 1
  obtain ⟨N, hN⟩ := hstab H
  refine ⟨N, fun n hn r hr => ?_⟩
  have hlt : Nat.pair j r < H := by
    have hle : Nat.pair j r ≤ (Finset.range h).sup (fun r => Nat.pair j r) :=
      Finset.le_sup (f := fun r => Nat.pair j r) (Finset.mem_range.mpr hr)
    omega
  exact hN n hn (Nat.pair j r) hlt

/-- Stage representative code built from the first `l` bits of coordinates `j ≤ m`,
and `0` for coordinates `j > m`. -/
noncomputable def stageRepCode (m l : ℕ) (s : ℕ → Bool) (j : ℕ) : ℝ :=
  if j ≤ m then dyadicMidpoint l (bitAt s j) else 0

/-- Every stage representative code lies in `CodeCube`. -/
theorem stageRepCode_mem_codeCube (m l : ℕ) (s : ℕ → Bool) :
    stageRepCode m l s ∈ CodeCube := by
  intro j _
  unfold stageRepCode
  split_ifs
  · unfold dyadicMidpoint
    have hlt : prefixVal l (bitAt s j) < 2 ^ l := prefixVal_lt l (bitAt s j)
    have hlt_real : (prefixVal l (bitAt s j) : ℝ) + 1 ≤ (2 : ℝ) ^ l := by
      have : prefixVal l (bitAt s j) + 1 ≤ 2 ^ l := hlt
      exact_mod_cast this
    have hnn : (0 : ℝ) ≤ (prefixVal l (bitAt s j) : ℝ) := Nat.cast_nonneg _
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    have hinv : (2 : ℝ) ^ (-(l : ℤ)) = ((2 : ℝ) ^ l)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hinv]
    constructor
    · have : 0 ≤ (2 * (prefixVal l (bitAt s j) : ℝ) + 1) * ((2 : ℝ) ^ l)⁻¹ := by positivity
      linarith
    · have hnum : 2 * (prefixVal l (bitAt s j) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ l := by linarith
      have hdiv : (2 * (prefixVal l (bitAt s j) : ℝ) + 1) * ((2 : ℝ) ^ l)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]
        linarith
      linarith
  · exact ⟨by norm_num, by norm_num⟩

/-- If `s_n` stabilizes prefix-wise to `sStar` and `m_n, l_n → ∞`, then the stage midpoint
representative codes `stageRepCode (m_n n) (l_n n) (s_n n)` also converge coordinatewise
to `stringToCode sStar`. -/
theorem tendsto_stageRepCode_of_prefix_stabilizes {s_n : ℕ → (ℕ → Bool)} {sStar : ℕ → Bool}
    {m_n l_n : ℕ → ℕ}
    (hstab : ∀ h : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i < h, s_n n i = sStar i)
    (hm : Tendsto m_n atTop atTop)
    (hl : Tendsto l_n atTop atTop) :
    Tendsto (fun n => stageRepCode (m_n n) (l_n n) (s_n n)) atTop (𝓝 (stringToCode sStar)) := by
  rw [tendsto_pi_nhds]
  intro j
  have hcode : Tendsto (fun n => stringToCode (s_n n) j) atTop (𝓝 (stringToCode sStar j)) :=
    (tendsto_pi_nhds.mp (tendsto_stringToCode_of_prefix_stabilizes hstab)) j
  rw [Metric.tendsto_atTop] at hcode ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcode (ε / 2) (by linarith)
  have hm_ev : ∀ᶠ n in atTop, j ≤ m_n n := hm.eventually (Filter.eventually_ge_atTop j)
  rw [Filter.eventually_atTop] at hm_ev
  obtain ⟨N₂, hN₂⟩ := hm_ev
  have hpow : Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl_ev : Tendsto (fun n => (1 / 2 : ℝ) ^ (l_n n)) atTop (𝓝 0) := hpow.comp hl
  rw [Metric.tendsto_atTop] at hl_ev
  obtain ⟨N₃, hN₃⟩ := hl_ev (ε / 2) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hjm : j ≤ m_n n := hN₂ n hn2
  have h1 : |stringToCode (s_n n) j - stringToCode sStar j| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n hn1
  have h2 : |bitsToReal (bitAt (s_n n) j) - dyadicMidpoint (l_n n) (bitAt (s_n n) j)| ≤
      (2 : ℝ) ^ (-(l_n n : ℤ)) :=
    abs_bitsToReal_sub_dyadicMidpoint (l_n n) (bitAt (s_n n) j)
  have h3 : (2 : ℝ) ^ (-(l_n n : ℤ)) < ε / 2 := by
    rw [two_zpow_neg_nat]
    have := hN₃ n hn3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (l_n n))] at this
    exact this
  rw [Real.dist_eq]
  unfold stageRepCode
  simp only [hjm, ↓reduceIte]
  have htri : |dyadicMidpoint (l_n n) (bitAt (s_n n) j) - stringToCode sStar j| ≤
      |dyadicMidpoint (l_n n) (bitAt (s_n n) j) - stringToCode (s_n n) j| +
      |stringToCode (s_n n) j - stringToCode sStar j| := by
    have : dyadicMidpoint (l_n n) (bitAt (s_n n) j) - stringToCode sStar j =
        (dyadicMidpoint (l_n n) (bitAt (s_n n) j) - stringToCode (s_n n) j) +
        (stringToCode (s_n n) j - stringToCode sStar j) := by ring
    rw [this]
    exact abs_add_le _ _
  rw [abs_sub_comm] at h2
  change |dyadicMidpoint (l_n n) (bitAt (s_n n) j) - stringToCode (s_n n) j| ≤
    (2 : ℝ) ^ (-(l_n n : ℤ)) at h2
  linarith

/-! ### Section 3: Cumulative finite-prefix binary tree and lexicographic selection -/

/-- Cumulative horizon length `max_{q ≤ p} H q`. -/
def maxH (H : ℕ → ℕ) (p : ℕ) : ℕ :=
  (Finset.range (p + 1)).sup H

lemma le_maxH (H : ℕ → ℕ) {q p : ℕ} (hq : q ≤ p) : H q ≤ maxH H p :=
  Finset.le_sup (f := H) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))

lemma maxH_mono (H : ℕ → ℕ) (p : ℕ) : maxH H p ≤ maxH H (p + 1) := by
  refine Finset.sup_mono ?_
  intro q hq
  simp only [Finset.mem_range] at hq ⊢
  omega

/-- Cumulative passing set at stage `p`: all bit strings passing every test `q ≤ p`. -/
def CumPass (Test : ℕ → (ℕ → Bool) → Prop) (p : ℕ) : Set (ℕ → Bool) :=
  { s : ℕ → Bool | ∀ q ≤ p, Test q s }

/-- Canonical zero-padded bit string of length `L` with big-endian integer value `k`. -/
def natToBits (L k : ℕ) (i : ℕ) : Bool :=
  if i < L then Nat.testBit k (L - 1 - i) else false

lemma natToBits_false_ge (L k i : ℕ) (hi : L ≤ i) : natToBits L k i = false := by
  unfold natToBits
  have hnot : ¬ i < L := by omega
  simp [hnot]

lemma prefixVal_natToBits (L k : ℕ) (hk : k < 2 ^ L) :
    prefixVal L (natToBits L k) = k := by
  induction L generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have hk0 : k = 0 := by omega
    simp [prefixVal_zero, hk0]
  | succ L ih =>
    rw [prefixVal_succ]
    have hdiv_lt : k / 2 < 2 ^ L := by
      rw [pow_succ'] at hk
      omega
    have hpref : prefixVal L (natToBits (L + 1) k) = prefixVal L (natToBits L (k / 2)) := by
      rw [prefixVal_eq_iff]
      intro i hi
      unfold natToBits
      have hi1 : i < L + 1 := Nat.lt_succ_of_lt hi
      simp only [hi, hi1, ↓reduceIte]
      have hexp : L + 1 - 1 - i = (L - 1 - i) + 1 := by omega
      rw [hexp, Nat.testBit_succ]
    rw [hpref, ih (k / 2) hdiv_lt]
    unfold natToBits
    have hlt : L < L + 1 := Nat.lt_succ_self L
    simp only [hlt, ↓reduceIte]
    have hsub : L + 1 - 1 - L = 0 := by omega
    rw [hsub, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

lemma natToBits_prefixVal_eq (L : ℕ) (s : ℕ → Bool) {i : ℕ} (hi : i < L) :
    natToBits L (prefixVal L s) i = s i := by
  have hval : prefixVal L (natToBits L (prefixVal L s)) = prefixVal L s :=
    prefixVal_natToBits L (prefixVal L s) (prefixVal_lt L s)
  exact (prefixVal_eq_iff L _ _).mp hval i hi

private lemma prefixVal_add_bounds (L d : ℕ) (s : ℕ → Bool) :
    2 ^ d * prefixVal L s ≤ prefixVal (L + d) s ∧
    prefixVal (L + d) s < 2 ^ d * (prefixVal L s + 1) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsucc : L + (d + 1) = (L + d) + 1 := by omega
    rw [hsucc, prefixVal_succ, pow_succ', mul_assoc, mul_assoc]
    cases s (L + d) <;> simp <;> omega

private lemma prefixVal_add_of_false_ge (L d : ℕ) {s : ℕ → Bool}
    (hfalse : ∀ i ≥ L, s i = false) :
    prefixVal (L + d) s = 2 ^ d * prefixVal L s := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsucc : L + (d + 1) = (L + d) + 1 := by omega
    rw [hsucc, prefixVal_succ, hfalse (L + d) (by omega), ih, pow_succ']
    simp [mul_assoc]

private lemma prefixVal_le_of_prefixVal_le_longer {h L : ℕ} (hle : h ≤ L)
    {s₁ s₂ : ℕ → Bool} (hval : prefixVal L s₁ ≤ prefixVal L s₂) :
    prefixVal h s₁ ≤ prefixVal h s₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hb1 := prefixVal_add_bounds h d s₁
  have hb2 := prefixVal_add_bounds h d s₂
  have hpow_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  by_contra hgt
  push Not at hgt
  have h1 : prefixVal h s₂ + 1 ≤ prefixVal h s₁ := hgt
  have h2 : 2 ^ d * (prefixVal h s₂ + 1) ≤ 2 ^ d * prefixVal h s₁ :=
    Nat.mul_le_mul_left (2 ^ d) h1
  omega

/-- Existence of a passing canonical prefix encoding at stage `p`. -/
lemma exists_passing_natToBits (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p : ℕ) :
    ∃ k : ℕ, k < 2 ^ (maxH H p) ∧ natToBits (maxH H p) k ∈ CumPass Test p := by
  obtain ⟨s₀, hs₀⟩ := hnonempty
  refine ⟨prefixVal (maxH H p) s₀, prefixVal_lt _ _, fun q hq => ?_⟩
  refine (hdep q (natToBits (maxH H p) (prefixVal (maxH H p) s₀)) s₀ ?_).mpr (hs₀ q)
  intro i hi
  exact natToBits_prefixVal_eq (maxH H p) s₀ (lt_of_lt_of_le hi (le_maxH H hq))

/-- Lexicographically least integer encoding of a passing prefix at stage `p`. -/
noncomputable def lexSelectVal (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_passing_natToBits H Test hdep hnonempty p)

/-- Lexicographically least passing infinite bit string at stage `p`, padded with `false`
beyond `maxH H p`. -/
noncomputable def lexSelect (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p : ℕ) : ℕ → Bool :=
  natToBits (maxH H p) (lexSelectVal H Test hdep hnonempty p)

/-- The lexicographically selected string at stage `p` passes all tests `q ≤ p`. -/
theorem lexSelect_mem_cumPass (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p : ℕ) :
    ∀ q ≤ p, Test q (lexSelect H Test hdep hnonempty p) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_passing_natToBits H Test hdep hnonempty p)).2

/-- All bits at or beyond `maxH H p` in `lexSelect ... p` are `false`. -/
lemma lexSelect_false_ge (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p i : ℕ) (hi : maxH H p ≤ i) :
    lexSelect H Test hdep hnonempty p i = false :=
  natToBits_false_ge (maxH H p) _ i hi

/-- Minimality of `lexSelect` at stage `p`: no string passing all tests `q ≤ p` has a
strictly smaller `(maxH H p)`-bit prefix. -/
lemma lexSelect_minimal (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p : ℕ)
    {s : ℕ → Bool} (hs : ∀ q ≤ p, Test q s) :
    prefixVal (maxH H p) (lexSelect H Test hdep hnonempty p) ≤ prefixVal (maxH H p) s := by
  have hlt : lexSelectVal H Test hdep hnonempty p < 2 ^ (maxH H p) :=
    (@Nat.find_spec _ (Classical.decPred _) (exists_passing_natToBits H Test hdep hnonempty p)).1
  have hval : prefixVal (maxH H p) (lexSelect H Test hdep hnonempty p) =
      lexSelectVal H Test hdep hnonempty p :=
    prefixVal_natToBits (maxH H p) _ hlt
  rw [hval]
  refine @Nat.find_min' _ (Classical.decPred _)
    (exists_passing_natToBits H Test hdep hnonempty p) (prefixVal (maxH H p) s) ?_
  refine ⟨prefixVal_lt _ _, fun q hq => ?_⟩
  refine (hdep q (natToBits (maxH H p) (prefixVal (maxH H p) s)) s ?_).mpr (hs q hq)
  intro i hi
  exact natToBits_prefixVal_eq (maxH H p) s (lt_of_lt_of_le hi (le_maxH H hq))

/-- Lexicographic monotonicity: as constraints accumulate from stage `p` to `p + 1`,
every `h`-bit prefix of `lexSelect` increases weakly. -/
theorem lexSelect_mono (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) (p h : ℕ) :
    prefixVal h (lexSelect H Test hdep hnonempty p) ≤
      prefixVal h (lexSelect H Test hdep hnonempty (p + 1)) := by
  have hpass : ∀ q ≤ p, Test q (lexSelect H Test hdep hnonempty (p + 1)) := fun q hq =>
    lexSelect_mem_cumPass H Test hdep hnonempty (p + 1) q (Nat.le_succ_of_le hq)
  have hbase : prefixVal (maxH H p) (lexSelect H Test hdep hnonempty p) ≤
      prefixVal (maxH H p) (lexSelect H Test hdep hnonempty (p + 1)) :=
    lexSelect_minimal H Test hdep hnonempty p hpass
  by_cases hh : h ≤ maxH H p
  · exact prefixVal_le_of_prefixVal_le_longer hh hbase
  · push Not at hh
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hh)
    rw [hd]
    rw [prefixVal_add_of_false_ge (maxH H p) d
      (fun i hi => lexSelect_false_ge H Test hdep hnonempty p i hi)]
    exact le_trans (Nat.mul_le_mul_left (2 ^ d) hbase)
      (prefixVal_add_bounds (maxH H p) d _).1

/-- Section 2.5 Headline Theorem: the sequence of lexicographically least cumulative passing
strings converges prefix-wise to a limiting string `sStar` that passes every finite test,
and the associated codes converge coordinatewise in `CodeCube` to `stringToCode sStar`. -/
theorem lexSelect_converges_to_passing_path (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀) :
    ∃ sStar : ℕ → Bool,
      (∀ h : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ i < h, lexSelect H Test hdep hnonempty p i = sStar i) ∧
      (∀ q : ℕ, Test q sStar) ∧
      Tendsto (fun p => stringToCode (lexSelect H Test hdep hnonempty p))
        atTop (𝓝 (stringToCode sStar)) := by
  obtain ⟨sStar, hstab⟩ := lex_exists_limit (lexSelect_mono H Test hdep hnonempty)
  refine ⟨sStar, hstab, ?_, tendsto_stringToCode_of_prefix_stabilizes hstab⟩
  intro q
  obtain ⟨N, hN⟩ := hstab (H q)
  let p : ℕ := max N q
  have hagree : ∀ i < H q, lexSelect H Test hdep hnonempty p i = sStar i :=
    hN p (le_max_left N q)
  have hpass : Test q (lexSelect H Test hdep hnonempty p) :=
    lexSelect_mem_cumPass H Test hdep hnonempty p q (le_max_right N q)
  exact (hdep q _ _ hagree).mp hpass

/-- Binary tree characterization of optimal codes (Section 2.5):
if every optimal code passes all tests `Test p` and every string passing `Test p` satisfies
`M(stringToCode s) ≤ JStar + 16 * η p` with `η p → 0`, then `s` represents an optimal code
if and only if `s` passes every test `Test p`. -/
theorem binaryTree_optimal_iff {M : (ℕ → ℝ) → ℝ} {JStar : ℝ} {η : ℕ → ℝ}
    (hJStar_le : ∀ c ∈ CodeCube, JStar ≤ M c)
    (hη : Tendsto η atTop (𝓝 0))
    {Test : ℕ → (ℕ → Bool) → Prop}
    (hopt_pass : ∀ s : ℕ → Bool, M (stringToCode s) = JStar → ∀ p, Test p s)
    (hpass_bound : ∀ p (s : ℕ → Bool), Test p s → M (stringToCode s) ≤ JStar + 16 * η p)
    (s : ℕ → Bool) :
    M (stringToCode s) = JStar ↔ ∀ p, Test p s := by
  constructor
  · exact hopt_pass s
  · intro hall
    apply le_antisymm
    · have htend : Tendsto (fun p => JStar + 16 * η p) atTop (𝓝 JStar) := by
        simpa using tendsto_const_nhds.add (hη.const_mul 16)
      exact ge_of_tendsto' htend (fun p => hpass_bound p s (hall p))
    · exact hJStar_le (stringToCode s) (stringToCode_mem_codeCube s)

/-- Combining `lexSelect_converges_to_passing_path` with `binaryTree_optimal_iff`:
the limiting code `stringToCode sStar` achieves the exact optimal value `JStar`, and
the values `M (stringToCode (lexSelect ... p))` converge to `JStar`. -/
theorem lexSelect_limit_optimal (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    {M : (ℕ → ℝ) → ℝ} {JStar : ℝ} {η : ℕ → ℝ}
    (hJStar_le : ∀ c ∈ CodeCube, JStar ≤ M c)
    (hopt_exists : ∃ c ∈ CodeCube, M c = JStar)
    (hη : Tendsto η atTop (𝓝 0))
    (hopt_pass : ∀ s : ℕ → Bool, M (stringToCode s) = JStar → ∀ p, Test p s)
    (hpass_bound : ∀ p (s : ℕ → Bool), Test p s → M (stringToCode s) ≤ JStar + 16 * η p) :
    ∃ hnonempty : (∃ s₀ : ℕ → Bool, ∀ p, Test p s₀),
      ∃ sStar : ℕ → Bool,
        (∀ h : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ i < h,
          lexSelect H Test hdep hnonempty p i = sStar i) ∧
        M (stringToCode sStar) = JStar ∧
        Tendsto (fun p => stringToCode (lexSelect H Test hdep hnonempty p))
          atTop (𝓝 (stringToCode sStar)) ∧
        Tendsto (fun p => M (stringToCode (lexSelect H Test hdep hnonempty p)))
          atTop (𝓝 JStar) := by
  have hnonempty : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀ := by
    obtain ⟨c, hc, hMc⟩ := hopt_exists
    obtain ⟨s₀, hs₀⟩ := exists_stringToCode c hc
    refine ⟨s₀, hopt_pass s₀ ?_⟩
    rw [hs₀, hMc]
  obtain ⟨sStar, hstab, hpass_all, htend_code⟩ :=
    lexSelect_converges_to_passing_path H Test hdep hnonempty
  have hopt_sStar : M (stringToCode sStar) = JStar :=
    (binaryTree_optimal_iff hJStar_le hη hopt_pass hpass_bound sStar).mpr hpass_all
  have htend_val : Tendsto (fun p => M (stringToCode (lexSelect H Test hdep hnonempty p)))
      atTop (𝓝 JStar) := by
    have hupper : Tendsto (fun p => JStar + 16 * η p) atTop (𝓝 JStar) := by
      simpa using tendsto_const_nhds.add (hη.const_mul 16)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro p
      exact hJStar_le _ (stringToCode_mem_codeCube _)
    · intro p
      exact hpass_bound p _ (lexSelect_mem_cumPass H Test hdep hnonempty p p le_rfl)
  exact ⟨hnonempty, sStar, hstab, hopt_sStar, htend_code, htend_val⟩

end Witsenhausen
