module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.PosteriorGaussian
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-!
# Witsenhausen's Counterexample — Section 2.2: Compactness and Existence of a Minimizing Code

This file formalizes the compactness of the code cube, continuity of the generating functions,
safeguarded decoders, risks, and value functional, and existence of a minimizing code from
Chapter 2, Section 2.2 of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Compactness of the code cube `CodeCube`**:
   - `CodeCube`, `isCompact_codeCube`, `codeCube_nonempty`
2. **Termwise derivative `A_c_deriv` and joint continuity on `CodeCube × ℝ`**:
   - `A_c_deriv`, `summable_A_c_deriv`
   - `continuousOn_A_c_eval`, `continuousOn_A_c_deriv_eval`
   - `continuous_A_c_in_z`, `continuous_A_c_deriv_in_z`
3. **Clipped decoder `g_c` and risk `R_c`**:
   - `g_c`, `continuousOn_g_c_code`, `continuous_g_c_in_y`
   - `R_c`, `R_c_nonneg`, `R_c_zero_le`, `continuous_R_c_in_t`, `continuousOn_R_c_code`
4. **Pointwise conditional minimizer existence, value functional `M_val`, and minimizing code**:
   - `Q_c`, `m_c`, `exists_minimizer_Q_c`, `m_c_nonneg`, `m_c_le`
   - `M_val`, `continuousOn_m_c_code`, `continuousOn_M_val`
   - `exists_minimizing_code`
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Compactness of the code cube `CodeCube` -/

/-- The code cube `[-1, 1]^ℕ` equipped with the product topology. -/
def CodeCube : Set (ℕ → ℝ) :=
  Set.pi Set.univ (fun _ : ℕ => Set.Icc (-1 : ℝ) 1)

/-- Tychonoff's theorem: the code cube `[-1, 1]^ℕ` is compact. -/
lemma isCompact_codeCube : IsCompact CodeCube :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

/-- The code cube is nonempty (witnessed by the zero code). -/
lemma codeCube_nonempty : CodeCube.Nonempty :=
  ⟨fun _ => 0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩

/-- Any code in `CodeCube` has coordinates bounded in absolute value by `1`. -/
lemma abs_le_one_of_mem_codeCube {c : ℕ → ℝ} (hc : c ∈ CodeCube) (j : ℕ) : |c j| ≤ 1 := by
  have h := hc j (Set.mem_univ j)
  exact abs_le.mpr h

/-! ### Section 2: Termwise derivative `A_c_deriv` and continuity in `(c, z)` -/

/-- Termwise derivative `A_c'(z) = ∑' j, (j + 1) * d_{j+1} * c_{j+1} * z^j`. -/
noncomputable def A_c_deriv (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * z ^ j

/-- Auxiliary majorant summability for `A_c_deriv`: for `R ≥ 0`,
`∑' j, (j + 1) * weightD (j + 1) * R^j` converges. -/
lemma summable_succ_mul_weightD_mul_pow {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * R ^ j) := by
  have hbase : Summable (fun j : ℕ => weightD (j + 1) * |2 * (R + 1)| ^ (j + 1)) :=
    (summable_weightD_mul_abs_pow (2 * (R + 1))).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt (weightD_pos (j + 1))))
      (pow_nonneg hR j)) (fun j => ?_) hbase
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have hnat : j + 1 ≤ 2 ^ (j + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast hnat
  have h2 : R ^ j ≤ (R + 1) ^ (j + 1) := by
    calc R ^ j ≤ (R + 1) ^ j := pow_le_pow_left₀ hR (by linarith) j
      _ ≤ (R + 1) ^ (j + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ j)
  have h3 : ((j + 1 : ℕ) : ℝ) * R ^ j ≤ |2 * (R + 1)| ^ (j + 1) := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (R + 1)), mul_pow]
    exact mul_le_mul h1 h2 (pow_nonneg hR j) (by positivity)
  have hwd : 0 ≤ weightD (j + 1) := le_of_lt (weightD_pos (j + 1))
  calc ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * R ^ j
      = weightD (j + 1) * (((j + 1 : ℕ) : ℝ) * R ^ j) := by ring
    _ ≤ weightD (j + 1) * |2 * (R + 1)| ^ (j + 1) :=
        mul_le_mul_of_nonneg_left h3 hwd

/-- Summability of the termwise derivative series `A_c_deriv c z` for `c ∈ CodeCube`. -/
theorem summable_A_c_deriv {c : ℕ → ℝ} (hc : c ∈ CodeCube) (z : ℝ) :
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * z ^ j) := by
  refine Summable.of_norm_bounded (summable_succ_mul_weightD_mul_pow (abs_nonneg z)) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (j + 1)), abs_of_pos (weightD_pos (j + 1)), abs_pow]
  have hcj : |c (j + 1)| ≤ 1 := abs_le_one_of_mem_codeCube hc (j + 1)
  have h1 : ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c (j + 1)| ≤
      ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * 1 :=
    mul_le_mul_of_nonneg_left hcj
      (mul_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt (weightD_pos (j + 1))))
  rw [mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg z) j)

/-- Joint continuity of `(c, z) ↦ A_c c z` on `CodeCube × [-M, M]`. -/
lemma continuousOn_A_c_prod_Icc (M : ℝ) (hM : 0 ≤ M) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => A_c p.1 p.2) (CodeCube ×ˢ Set.Icc (-M) M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  unfold A_c
  refine continuous_tsum
    (f := fun (j : ℕ) (p : ↥(CodeCube ×ˢ Set.Icc (-M) M)) =>
      weightD j * p.1.1 j * p.1.2 ^ j)
    (u := fun j : ℕ => weightD j * |M| ^ j)
    ?_ (summable_weightD_mul_abs_pow M) ?_
  · intro j
    have hc1 : Continuous (fun p : ↥(CodeCube ×ˢ Set.Icc (-M) M) => p.1.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
    have hc2 : Continuous (fun p : ↥(CodeCube ×ˢ Set.Icc (-M) M) => p.1.2 ^ j) :=
      (continuous_pow j).comp (continuous_snd.comp continuous_subtype_val)
    exact (continuous_const.mul hc1).mul hc2
  · intro j p
    rcases p with ⟨⟨c, z⟩, hc, hz⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weightD_pos j), abs_pow,
        abs_of_nonneg hM]
    have hcj : |c j| ≤ 1 := abs_le_one_of_mem_codeCube hc j
    have hzm : |z| ≤ M := abs_le.mpr hz
    have h1 : weightD j * |c j| ≤ weightD j := by
      have := mul_le_mul_of_nonneg_left hcj (le_of_lt (weightD_pos j))
      simpa using this
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg z) hzm j)
      (pow_nonneg (abs_nonneg z) j) (le_of_lt (weightD_pos j))

/-- Joint continuity of `(c, z) ↦ A_c c z` on `CodeCube × ℝ`. -/
lemma continuousOn_A_c_prod :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => A_c p.1 p.2) (CodeCube ×ˢ Set.univ) := by
  intro ⟨c, z⟩ ⟨hc, _⟩
  set M : ℝ := |z| + 1
  have hM : 0 ≤ M := by positivity
  have hcont := continuousOn_A_c_prod_Icc M hM ⟨c, z⟩
    ⟨hc, abs_le.mp (by linarith : |z| ≤ M)⟩
  have hnhds : CodeCube ×ˢ Set.Icc (-M) M ∈ 𝓝[CodeCube ×ˢ Set.univ] (c, z) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (by
      rw [nhdsWithin_univ]
      exact Icc_mem_nhds (by linarith [neg_abs_le z]) (by linarith [le_abs_self z]))
  exact hcont.mono_of_mem_nhdsWithin hnhds

/-- Joint continuity of `(c, z) ↦ A_c_deriv c z` on `CodeCube × [-M, M]`. -/
lemma continuousOn_A_c_deriv_prod_Icc (M : ℝ) (hM : 0 ≤ M) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => A_c_deriv p.1 p.2) (CodeCube ×ˢ Set.Icc (-M) M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  unfold A_c_deriv
  refine continuous_tsum
    (f := fun (j : ℕ) (p : ↥(CodeCube ×ˢ Set.Icc (-M) M)) =>
      ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * p.1.1 (j + 1) * p.1.2 ^ j)
    (u := fun j : ℕ => ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * M ^ j)
    ?_ (summable_succ_mul_weightD_mul_pow hM) ?_
  · intro j
    have hc1 : Continuous (fun p : ↥(CodeCube ×ˢ Set.Icc (-M) M) => p.1.1 (j + 1)) :=
      (continuous_apply (j + 1)).comp (continuous_fst.comp continuous_subtype_val)
    have hc2 : Continuous (fun p : ↥(CodeCube ×ˢ Set.Icc (-M) M) => p.1.2 ^ j) :=
      (continuous_pow j).comp (continuous_snd.comp continuous_subtype_val)
    exact (continuous_const.mul hc1).mul hc2
  · intro j p
    rcases p with ⟨⟨c, z⟩, hc, hz⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (j + 1)), abs_of_pos (weightD_pos (j + 1)), abs_pow]
    have hcj : |c (j + 1)| ≤ 1 := abs_le_one_of_mem_codeCube hc (j + 1)
    have hzm : |z| ≤ M := abs_le.mpr hz
    have h1 : ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * |c (j + 1)| ≤
        ((j + 1 : ℕ) : ℝ) * weightD (j + 1) := by
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * weightD (j + 1) :=
        mul_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt (weightD_pos (j + 1)))
      have := mul_le_mul_of_nonneg_left hcj hnn
      simpa using this
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg z) hzm j)
      (pow_nonneg (abs_nonneg z) j)
      (mul_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt (weightD_pos (j + 1))))

/-- Joint continuity of `(c, z) ↦ A_c_deriv c z` on `CodeCube × ℝ`. -/
lemma continuousOn_A_c_deriv_prod :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => A_c_deriv p.1 p.2) (CodeCube ×ˢ Set.univ) := by
  intro ⟨c, z⟩ ⟨hc, _⟩
  set M : ℝ := |z| + 1
  have hM : 0 ≤ M := by positivity
  have hcont := continuousOn_A_c_deriv_prod_Icc M hM ⟨c, z⟩
    ⟨hc, abs_le.mp (by linarith : |z| ≤ M)⟩
  have hnhds : CodeCube ×ˢ Set.Icc (-M) M ∈ 𝓝[CodeCube ×ˢ Set.univ] (c, z) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (by
      rw [nhdsWithin_univ]
      exact Icc_mem_nhds (by linarith [neg_abs_le z]) (by linarith [le_abs_self z]))
  exact hcont.mono_of_mem_nhdsWithin hnhds

/-- Helper: restricting a jointly continuous map on `S × Set.univ` to a fixed second coordinate. -/
lemma continuousOn_fst_slice {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α → β → γ} {S : Set α}
    (hF : ContinuousOn (fun p : α × β => F p.1 p.2) (S ×ˢ Set.univ)) (b : β) :
    ContinuousOn (fun a => F a b) S :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ha => ⟨ha, Set.mem_univ b⟩)

/-- Helper: restricting a jointly continuous map on `S × Set.univ` to a fixed first coordinate. -/
lemma continuous_snd_slice {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α → β → γ} {S : Set α}
    (hF : ContinuousOn (fun p : α × β => F p.1 p.2) (S ×ˢ Set.univ)) {a : α} (ha : a ∈ S) :
    Continuous (fun b => F a b) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun b _ => ⟨ha, Set.mem_univ b⟩)

/-- Helper: composing a jointly continuous map on `S × Set.univ` with continuous maps. -/
lemma continuous_comp_prod_univ {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {F : α → β → γ} {S : Set α}
    (hF : ContinuousOn (fun p : α × β => F p.1 p.2) (S ×ˢ Set.univ))
    {f : δ → α} {g : δ → β} (hf : Continuous f) (hg : Continuous g) (hS : ∀ d, f d ∈ S) :
    Continuous (fun d => F (f d) (g d)) :=
  hF.comp_continuous (hf.prodMk hg) (fun d => ⟨hS d, Set.mem_univ (g d)⟩)

/-- For fixed `z : ℝ`, `c ↦ A_c c z` is continuous on `CodeCube`. -/
theorem continuousOn_A_c_eval (z : ℝ) :
    ContinuousOn (fun c => A_c c z) CodeCube :=
  continuousOn_fst_slice continuousOn_A_c_prod z

/-- For fixed `z : ℝ`, `c ↦ A_c_deriv c z` is continuous on `CodeCube`. -/
theorem continuousOn_A_c_deriv_eval (z : ℝ) :
    ContinuousOn (fun c => A_c_deriv c z) CodeCube :=
  continuousOn_fst_slice continuousOn_A_c_deriv_prod z

/-- For fixed `c ∈ CodeCube`, `z ↦ A_c c z` is continuous on `ℝ`. -/
theorem continuous_A_c_in_z {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (A_c c) :=
  continuous_snd_slice continuousOn_A_c_prod hc

/-- For fixed `c ∈ CodeCube`, `z ↦ A_c_deriv c z` is continuous on `ℝ`. -/
theorem continuous_A_c_deriv_in_z {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (A_c_deriv c) :=
  continuous_snd_slice continuousOn_A_c_deriv_prod hc

/-! ### Section 3: Clipped decoder `g_c` continuity and risk `R_c` -/

/-- Clipped, denominator-floored decoder `g_c(y)` attached to a code `c`. -/
noncomputable def g_c (B H : ℝ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  clippedDecoder B H (A_c c) (A_c_deriv c) y

/-- Joint continuity of `(c, y) ↦ g_c B H c y` on `CodeCube × ℝ`. -/
lemma continuousOn_g_c_prod (B H : ℝ) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => g_c B H p.1 p.2) (CodeCube ×ˢ Set.univ) := by
  unfold g_c clippedDecoder clip linearEnvelope denomFloor
  have hL : ContinuousOn (fun p : (ℕ → ℝ) × ℝ => 2 * |p.2| + B) (CodeCube ×ˢ Set.univ) :=
    ((continuous_const.mul (continuous_abs.comp continuous_snd)).add continuous_const).continuousOn
  have hb : ContinuousOn (fun p : (ℕ → ℝ) × ℝ => Real.exp (-H * (1 + |p.2|)))
      (CodeCube ×ˢ Set.univ) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_abs.comp continuous_snd)))).continuousOn
  have hden : ContinuousOn
      (fun p : (ℕ → ℝ) × ℝ => max (Real.exp (-H * (1 + |p.2|))) (A_c p.1 p.2))
      (CodeCube ×ˢ Set.univ) :=
    hb.sup continuousOn_A_c_prod
  have hden_ne : ∀ p ∈ CodeCube ×ˢ (Set.univ : Set ℝ),
      max (Real.exp (-H * (1 + |p.2|))) (A_c p.1 p.2) ≠ 0 := by
    intro p _
    exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _))
  have hratio : ContinuousOn
      (fun p : (ℕ → ℝ) × ℝ =>
        A_c_deriv p.1 p.2 / max (Real.exp (-H * (1 + |p.2|))) (A_c p.1 p.2))
      (CodeCube ×ˢ Set.univ) :=
    continuousOn_A_c_deriv_prod.div hden hden_ne
  exact hL.neg.sup (hL.inf hratio)

/-- For fixed `B, H, y`, `c ↦ g_c B H c y` is continuous on `CodeCube`. -/
theorem continuousOn_g_c_code (B H y : ℝ) :
    ContinuousOn (fun c => g_c B H c y) CodeCube :=
  continuousOn_fst_slice (continuousOn_g_c_prod B H) y

/-- For fixed `B, H` and `c ∈ CodeCube`, `y ↦ g_c B H c y` is continuous on `ℝ`. -/
theorem continuous_g_c_in_y (B H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (g_c B H c) :=
  continuous_snd_slice (continuousOn_g_c_prod B H) hc

/-- Second-stage expected squared estimation risk `R_c(t) = E[(t - g_c(t + V))²]`. -/
noncomputable def R_c (B H : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∫ v : ℝ, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss

/-- `R_c B H c t ≥ 0`. -/
lemma R_c_nonneg (B H : ℝ) (c : ℕ → ℝ) (t : ℝ) : 0 ≤ R_c B H c t :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Section 2.2 risk bound at zero: for `B ≥ 0` and `c ∈ CodeCube`,
`R_c B H c 0 ≤ 8 + 2 * B²`. -/
theorem R_c_zero_le {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    R_c B H c 0 ≤ 8 + 2 * B ^ 2 := by
  unfold R_c g_c
  have heq : (fun v : ℝ => ((0 : ℝ) - clippedDecoder B H (A_c c) (A_c_deriv c) (0 + v)) ^ 2) =
      fun v => (clippedDecoder B H (A_c c) (A_c_deriv c) v) ^ 2 := by
    ext v; ring_nf
  rw [heq]
  exact clippedDecoder_risk_zero_le hB H
    (continuous_A_c_in_z hc).measurable
    (continuous_A_c_deriv_in_z hc).measurable

/-- Pointwise quadratic majorant for `(t - g_c(t + v))²` when `|t| ≤ M` and `B ≥ 0`. -/
lemma risk_integrand_le_majorant {B M : ℝ} (hB : 0 ≤ B) (_hM : 0 ≤ M) (H : ℝ)
    (c : ℕ → ℝ) {t : ℝ} (ht : |t| ≤ M) (v : ℝ) :
    (t - g_c B H c (t + v)) ^ 2 ≤ 2 * (3 * M + B) ^ 2 + 8 * v ^ 2 := by
  have hg : |g_c B H c (t + v)| ≤ 2 * |t + v| + B := abs_clippedDecoder_le hB H _ _ _
  have habs : |t - g_c B H c (t + v)| ≤ (3 * M + B) + 2 * |v| := by
    have htri1 : |t - g_c B H c (t + v)| ≤ |t| + |g_c B H c (t + v)| := abs_sub _ _
    have htri2 : |t + v| ≤ |t| + |v| := abs_add_le _ _
    linarith
  have hsq1 : (t - g_c B H c (t + v)) ^ 2 ≤ ((3 * M + B) + 2 * |v|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : ((3 * M + B) + 2 * |v|) ^ 2 ≤ 2 * (3 * M + B) ^ 2 + 8 * v ^ 2 := by
    have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith [sq_nonneg ((3 * M + B) - 2 * |v|)]
  linarith

/-- Joint continuity of `(c, t) ↦ R_c B H c t` on `CodeCube × [-M, M]`. -/
lemma continuousOn_R_c_prod_Icc {B : ℝ} (hB : 0 ≤ B) (H : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => R_c B H p.1 p.2) (CodeCube ×ˢ Set.Icc (-M) M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  unfold R_c
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : ↥(CodeCube ×ˢ Set.Icc (-M) M)) (v : ℝ) => (p.1.2 - g_c B H p.1.1 (p.1.2 + v)) ^ 2)
    (bound := fun v : ℝ => 2 * (3 * M + B) ^ 2 + 8 * v ^ 2) ?_ ?_ ?_ ?_
  · intro ⟨⟨c, t⟩, hc, _⟩
    have hcont : Continuous (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) :=
      (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
    exact hcont.aestronglyMeasurable
  · intro ⟨⟨c, t⟩, _, ht⟩
    refine Filter.Eventually.of_forall (fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact risk_integrand_le_majorant hB hM H c (abs_le.mpr ht) v
  · exact (integrable_const (2 * (3 * M + B) ^ 2)).add (integrable_sq_stdGauss.const_mul 8)
  · refine Filter.Eventually.of_forall (fun v => ?_)
    have hgc : Continuous (fun p : ↥(CodeCube ×ˢ Set.Icc (-M) M) => g_c B H p.1.1 (p.1.2 + v)) :=
      continuous_comp_prod_univ (continuousOn_g_c_prod B H)
        (continuous_fst.comp continuous_subtype_val)
        ((continuous_snd.comp continuous_subtype_val).add continuous_const)
        (fun p => p.2.1)
    exact ((continuous_snd.comp continuous_subtype_val).sub hgc).pow 2

/-- Joint continuity of `(c, t) ↦ R_c B H c t` on `CodeCube × ℝ`. -/
lemma continuousOn_R_c_prod {B : ℝ} (hB : 0 ≤ B) (H : ℝ) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℝ => R_c B H p.1 p.2) (CodeCube ×ˢ Set.univ) := by
  intro ⟨c, t⟩ ⟨hc, _⟩
  set M : ℝ := |t| + 1
  have hM : 0 ≤ M := by positivity
  have hcont := continuousOn_R_c_prod_Icc hB H M hM ⟨c, t⟩
    ⟨hc, abs_le.mp (by linarith : |t| ≤ M)⟩
  have hnhds : CodeCube ×ˢ Set.Icc (-M) M ∈ 𝓝[CodeCube ×ˢ Set.univ] (c, t) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (by
      rw [nhdsWithin_univ]
      exact Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
  exact hcont.mono_of_mem_nhdsWithin hnhds

/-- For fixed `B ≥ 0`, `H`, and `c ∈ CodeCube`, `t ↦ R_c B H c t` is continuous on `ℝ`. -/
theorem continuous_R_c_in_t {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (R_c B H c) :=
  continuous_snd_slice (continuousOn_R_c_prod hB H) hc

/-- For fixed `B ≥ 0`, `H`, and `t : ℝ`, `c ↦ R_c B H c t` is continuous on `CodeCube`. -/
theorem continuousOn_R_c_code {B : ℝ} (hB : 0 ≤ B) (H t : ℝ) :
    ContinuousOn (fun c => R_c B H c t) CodeCube :=
  continuousOn_fst_slice (continuousOn_R_c_prod hB H) t

/-! ### Section 4: Conditional minimizer existence, value functional `M_val`, and minimizing code -/

/-- Pointwise conditional loss `Q_c(x, t) = k (t - x)² + R_c(t)`. -/
noncomputable def Q_c (k B H : ℝ) (c : ℕ → ℝ) (x t : ℝ) : ℝ :=
  condLoss k (R_c B H c) x t

/-- Pointwise minimal conditional loss `m_c(x) = inf_t Q_c(x, t)`. -/
noncomputable def m_c (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range (Q_c k B H c x))

/-- Value functional `M(c) = E[m_c(σ U)]`. -/
noncomputable def M_val (k σ B H : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∫ u : ℝ, m_c k B H c (σ * u) ∂stdGauss

/-- Coercivity outside the compact action window: if `|t| > 2|x| + √((8 + 2B²)/k)`, then
`Q_c k B H c x 0 < Q_c k B H c x t`. -/
lemma Q_c_zero_lt_of_abs_gt {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x t : ℝ)
    (ht : 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) < |t|) :
    Q_c k B H c x 0 < Q_c k B H c x t := by
  set D : ℝ := 8 + 2 * B ^ 2
  have hD : 0 ≤ D := by positivity
  have hdk : 0 ≤ D / k := div_nonneg hD (le_of_lt hk)
  have htx : |x| + Real.sqrt (D / k) < |t - x| := by
    have htri : |t| ≤ |t - x| + |x| := by
      have : t = (t - x) + x := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    linarith
  have hsq_lt : (|x| + Real.sqrt (D / k)) ^ 2 < (t - x) ^ 2 := by
    rw [← sq_abs (t - x)]
    have hnn : 0 ≤ |x| + Real.sqrt (D / k) := by positivity
    nlinarith
  have hsq_rhs : x ^ 2 + D / k ≤ (|x| + Real.sqrt (D / k)) ^ 2 := by
    have hsqrt_sq : (Real.sqrt (D / k)) ^ 2 = D / k := Real.sq_sqrt hdk
    have hcross : 0 ≤ 2 * |x| * Real.sqrt (D / k) := by positivity
    calc x ^ 2 + D / k = |x| ^ 2 + (Real.sqrt (D / k)) ^ 2 := by rw [sq_abs, hsqrt_sq]
      _ ≤ (|x| + Real.sqrt (D / k)) ^ 2 := by nlinarith
  have hmul : k * (x ^ 2 + D / k) < k * (t - x) ^ 2 :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt hsq_rhs hsq_lt) hk
  have hkD : k * (x ^ 2 + D / k) = k * x ^ 2 + D := by
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hk)]
  have hR0 : R_c B H c 0 ≤ D := R_c_zero_le hB H hc
  have hRt : 0 ≤ R_c B H c t := R_c_nonneg B H c t
  unfold Q_c condLoss
  have h0 : k * (0 - x) ^ 2 = k * x ^ 2 := by ring
  linarith

/-- Section 2.2: existence of a global minimizer of `Q_c k B H c x` for `k > 0`, `B ≥ 0`,
`c ∈ CodeCube`. -/
theorem exists_minimizer_Q_c {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x : ℝ) :
    ∃ t : ℝ, IsMinOn (Q_c k B H c x) Set.univ t := by
  set M : ℝ := 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k)
  have hM : 0 ≤ M := by positivity
  have hcont : Continuous (Q_c k B H c x) := by
    unfold Q_c condLoss
    exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add
      (continuous_R_c_in_t hB H hc)
  have hne : (Set.Icc (-M) M).Nonempty := ⟨0, by linarith, hM⟩
  obtain ⟨t, ht_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  refine ⟨t, fun s _ => ?_⟩
  by_cases hs : |s| ≤ M
  · exact ht_min (abs_le.mp hs)
  · push Not at hs
    have h0mem : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, hM⟩
    have ht0 : Q_c k B H c x t ≤ Q_c k B H c x 0 := ht_min h0mem
    have h0s : Q_c k B H c x 0 < Q_c k B H c x s := Q_c_zero_lt_of_abs_gt hk hB H hc x s hs
    exact le_of_lt (lt_of_le_of_lt ht0 h0s)

/-- `Q_c k B H c x t ≥ 0` when `k ≥ 0`. -/
lemma Q_c_nonneg {k : ℝ} (hk : 0 ≤ k) (B H : ℝ) (c : ℕ → ℝ) (x t : ℝ) :
    0 ≤ Q_c k B H c x t := by
  unfold Q_c condLoss
  exact add_nonneg (mul_nonneg hk (sq_nonneg _)) (R_c_nonneg B H c t)

/-- `m_c k B H c x ≥ 0` when `k ≥ 0`. -/
lemma m_c_nonneg {k : ℝ} (hk : 0 ≤ k) (B H : ℝ) (c : ℕ → ℝ) (x : ℝ) :
    0 ≤ m_c k B H c x := by
  unfold m_c
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact Q_c_nonneg hk B H c x t

/-- Comparison with `t = 0`: `m_c k B H c x ≤ k * x² + (8 + 2 * B²)`. -/
lemma m_c_le {k B : ℝ} (hk : 0 ≤ k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x : ℝ) :
    m_c k B H c x ≤ k * x ^ 2 + (8 + 2 * B ^ 2) := by
  have hbdd : BddBelow (Set.range (Q_c k B H c x)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact Q_c_nonneg hk B H c x t⟩
  have hle0 : m_c k B H c x ≤ Q_c k B H c x 0 := csInf_le hbdd ⟨0, rfl⟩
  have hR0 : R_c B H c 0 ≤ 8 + 2 * B ^ 2 := R_c_zero_le hB H hc
  have hQ0 : Q_c k B H c x 0 = k * x ^ 2 + R_c B H c 0 := by
    unfold Q_c condLoss; ring
  linarith

/-- For any `M ≥ 2|x| + √((8 + 2B²)/k)`, the global infimum `m_c` equals the infimum
restricted to the compact interval `[-M, M]`. -/
lemma m_c_eq_sInf_Icc {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x M : ℝ)
    (hM : 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) ≤ M) :
    m_c k B H c x = sInf ((Q_c k B H c x) '' Set.Icc (-M) M) := by
  obtain ⟨t, ht_min⟩ := exists_minimizer_Q_c hk hB H hc x
  have ht_abs : |t| ≤ 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) :=
    minimizer_abs_le hk (by positivity) (R_c_nonneg B H c) (R_c_zero_le hB H hc) ht_min
  have ht_mem : t ∈ Set.Icc (-M) M := abs_le.mp (le_trans ht_abs hM)
  have hm1 : m_c k B H c x = Q_c k B H c x t := by
    unfold m_c
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H c x s⟩ ⟨t, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨s, rfl⟩
      exact ht_min (Set.mem_univ s)
  have hm2 : sInf ((Q_c k B H c x) '' Set.Icc (-M) M) = Q_c k B H c x t := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H c x s⟩
        ⟨t, ht_mem, rfl⟩
    · refine le_csInf ⟨Q_c k B H c x t, t, ht_mem, rfl⟩ ?_
      rintro _ ⟨s, _, rfl⟩
      exact ht_min (Set.mem_univ s)
  rw [hm1, hm2]

/-- General Berge continuity lemma: if `F : α × ℝ → ℝ` is jointly continuous on `S × K`
where `K` is compact and nonempty, then `a ↦ sInf (F a '' K)` is continuous on `S`. -/
lemma continuousOn_sInf_compact {α : Type*} [TopologicalSpace α]
    {S : Set α} {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {F : α → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (S ×ˢ K)) :
    ContinuousOn (fun a => sInf ((F a) '' K)) S := by
  intro a₀ ha₀
  change Tendsto (fun a => sInf ((F a) '' K)) (𝓝[S] a₀) (𝓝 (sInf ((F a₀) '' K)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- For each a ∈ S, F a is continuous on compact K, hence bounded below on K
  have hbdd : ∀ a ∈ S, BddBelow ((F a) '' K) := fun a ha => by
    have hcont : ContinuousOn (F a) K :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨ha, ht⟩)
    exact (hK.image_of_continuousOn hcont).bddBelow
  -- Step 1 (Upper bound): pick a minimizer t₀ ∈ K of F a₀
  have hcont₀ : ContinuousOn (F a₀) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨ha₀, ht⟩)
  obtain ⟨t₀, ht₀K, ht₀_min⟩ := hK.exists_isMinOn hKne hcont₀
  have hm₀_eq : sInf ((F a₀) '' K) = F a₀ t₀ := by
    apply le_antisymm
    · exact csInf_le (hbdd a₀ ha₀) ⟨t₀, ht₀K, rfl⟩
    · refine le_csInf (hKne.image (F a₀)) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ht₀_min ht
  have hcont_t₀ : ContinuousWithinAt (fun a => F a t₀) S a₀ :=
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ha => ⟨ha, ht₀K⟩)) a₀ ha₀
  have hupper : ∀ᶠ a in 𝓝[S] a₀, F a t₀ < F a₀ t₀ + ε := by
    have hmem : Set.Iio (F a₀ t₀ + ε) ∈ 𝓝 (F a₀ t₀) := Iio_mem_nhds (by linarith)
    exact hcont_t₀ hmem
  -- Step 2 (Lower bound): by compactness of K, find U ∈ 𝓝[S] a₀ such that
  -- ∀ a ∈ U, ∀ t ∈ K, F a₀ t₀ - ε < F a t
  have hopen_cover : ∀ t ∈ K, ∃ U ∈ 𝓝[S] a₀, ∃ V ∈ 𝓝 t,
      ∀ a ∈ U, ∀ s ∈ V ∩ K, F a₀ t₀ - ε < F a s := by
    intro t htK
    have hlt : F a₀ t₀ - ε < F a₀ t := by
      have hmin : F a₀ t₀ ≤ F a₀ t := ht₀_min htK
      linarith
    have hmem : Set.Ioi (F a₀ t₀ - ε) ∈ 𝓝 (F a₀ t) := Ioi_mem_nhds hlt
    have hpre : (Function.uncurry F) ⁻¹' Set.Ioi (F a₀ t₀ - ε) ∈ 𝓝[S ×ˢ K] (a₀, t) :=
      hF (a₀, t) ⟨ha₀, htK⟩ hmem
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨U, hU, V', hV', hsub⟩
    rw [mem_nhdsWithin] at hV'
    rcases hV' with ⟨V, hVopen, htV, hVK_sub⟩
    refine ⟨U, hU, V, hVopen.mem_nhds htV, fun a ha s hs => ?_⟩
    exact hsub (Set.mk_mem_prod ha (hVK_sub hs))
  choose U_of hU_of V_of hV_of hUV_bound using hopen_cover
  -- Cover K by open interiors of V_of t
  have hcover : K ⊆ ⋃ t : K, interior (V_of t.1 t.2) := fun t ht =>
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.mpr (hV_of t ht)⟩
  obtain ⟨fin, hfin⟩ := hK.elim_finite_subcover
    (fun t : K => interior (V_of t.1 t.2))
    (fun _ => isOpen_interior) hcover
  have hU_inter : (⋂ t ∈ fin, U_of t.1 t.2) ∈ 𝓝[S] a₀ :=
    (Filter.biInter_finset_mem fin).mpr (fun t _ => hU_of t.1 t.2)
  have hlower : ∀ᶠ a in 𝓝[S] a₀, a ∈ (⋂ t ∈ fin, U_of t.1 t.2) ∩ S :=
    Filter.inter_mem hU_inter self_mem_nhdsWithin
  -- Combine upper and lower bounds
  filter_upwards [hupper, hlower] with a ha_up ⟨ha_U, haS⟩
  rw [Real.dist_eq, abs_lt, hm₀_eq]
  constructor
  · -- Lower bound: F a₀ t₀ - ε < sInf (F a '' K)
    -- Actually we get F a₀ t₀ - ε / 2 ≤ sInf (F a '' K) if we used ε / 2; let's use ε/2 or show strict!
    -- Since K is compact, sInf (F a '' K) is attained at some s_a ∈ K!
    have hcont_a : ContinuousOn (F a) K :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨haS, ht⟩)
    obtain ⟨s_a, hs_aK, hs_a_min⟩ := hK.exists_isMinOn hKne hcont_a
    have hma_eq : sInf ((F a) '' K) = F a s_a := by
      apply le_antisymm
      · exact csInf_le (hbdd a haS) ⟨s_a, hs_aK, rfl⟩
      · refine le_csInf (hKne.image (F a)) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hs_a_min ht
    rw [hma_eq]
    have hs_in := hfin hs_aK
    simp only [Set.mem_iUnion] at hs_in
    rcases hs_in with ⟨t, ht_fin, hs_int⟩
    have ha_Ut : a ∈ U_of t.1 t.2 := by
      simp only [Set.mem_iInter] at ha_U
      exact ha_U t ht_fin
    have hlt := hUV_bound t.1 t.2 a ha_Ut s_a ⟨interior_subset hs_int, hs_aK⟩
    linarith
  · -- Upper bound: sInf (F a '' K) - F a₀ t₀ < ε
    have hle : sInf ((F a) '' K) ≤ F a t₀ := csInf_le (hbdd a haS) ⟨t₀, ht₀K, rfl⟩
    linarith

/-- For fixed `k > 0`, `B ≥ 0`, `H`, `x : ℝ`, `c ↦ m_c k B H c x` is continuous on `CodeCube`. -/
theorem continuousOn_m_c_code {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H x : ℝ) :
    ContinuousOn (fun c => m_c k B H c x) CodeCube := by
  set M : ℝ := 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k)
  have hM : 0 ≤ M := by positivity
  have hK : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  have hKne : (Set.Icc (-M) M).Nonempty := ⟨0, by linarith, hM⟩
  have hQ : ContinuousOn (Function.uncurry (fun c t => Q_c k B H c x t))
      (CodeCube ×ˢ Set.Icc (-M) M) := by
    have h1 : ContinuousOn (fun p : (ℕ → ℝ) × ℝ => k * (p.2 - x) ^ 2)
        (CodeCube ×ˢ Set.Icc (-M) M) :=
      (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2)).continuousOn
    have h2 : ContinuousOn (fun p : (ℕ → ℝ) × ℝ => R_c B H p.1 p.2)
        (CodeCube ×ˢ Set.Icc (-M) M) :=
      continuousOn_R_c_prod_Icc hB H M hM
    exact h1.add h2
  have hcont := continuousOn_sInf_compact hK hKne hQ
  refine hcont.congr (fun c hc => ?_)
  exact m_c_eq_sInf_Icc hk hB H hc x M le_rfl

/-- For fixed `k > 0`, `B ≥ 0`, `H`, and `c ∈ CodeCube`, `x ↦ m_c k B H c x` is continuous on `ℝ`. -/
theorem continuous_m_c_in_x {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    Continuous (m_c k B H c) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set X : ℝ := |x₀| + 1
  set M : ℝ := 2 * X + Real.sqrt ((8 + 2 * B ^ 2) / k)
  have hX : 0 ≤ X := by positivity
  have hM : 0 ≤ M := by positivity
  have hK : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  have hKne : (Set.Icc (-M) M).Nonempty := ⟨0, by linarith, hM⟩
  have hQ : ContinuousOn (Function.uncurry (fun x t => Q_c k B H c x t))
      (Set.Icc (-X) X ×ˢ Set.Icc (-M) M) := by
    have h1 : Continuous (fun p : ℝ × ℝ => k * (p.2 - p.1) ^ 2) :=
      continuous_const.mul ((continuous_snd.sub continuous_fst).pow 2)
    have h2 : Continuous (fun p : ℝ × ℝ => R_c B H c p.2) :=
      (continuous_R_c_in_t hB H hc).comp continuous_snd
    exact (h1.add h2).continuousOn
  have hcont_Icc : ContinuousOn (m_c k B H c) (Set.Icc (-X) X) := by
    refine (continuousOn_sInf_compact hK hKne hQ).congr (fun x hx => ?_)
    have hxM : 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) ≤ M := by
      have : |x| ≤ X := abs_le.mpr hx
      linarith
    exact m_c_eq_sInf_Icc hk hB H hc x M hxM
  have hmem : Set.Icc (-X) X ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith [neg_abs_le x₀]) (by linarith [le_abs_self x₀])
  exact hcont_Icc.continuousAt hmem

/-- Section 2.2: the value functional `M_val k σ B H` is continuous on `CodeCube`. -/
theorem continuousOn_M_val {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (σ H : ℝ) :
    ContinuousOn (M_val k σ B H) CodeCube := by
  rw [continuousOn_iff_continuous_domRestrict]
  unfold M_val
  refine MeasureTheory.continuous_of_dominated
    (F := fun (c : ↥CodeCube) (u : ℝ) => m_c k B H c.1 (σ * u))
    (bound := fun u : ℝ => k * σ ^ 2 * u ^ 2 + (8 + 2 * B ^ 2)) ?_ ?_ ?_ ?_
  · intro c
    have hcont : Continuous (fun u : ℝ => m_c k B H c.1 (σ * u)) :=
      (continuous_m_c_in_x hk hB H c.2).comp (continuous_const.mul continuous_id)
    exact hcont.aestronglyMeasurable
  · intro c
    refine Filter.Eventually.of_forall (fun u => ?_)
    rw [Real.norm_of_nonneg (m_c_nonneg (le_of_lt hk) B H c.1 (σ * u))]
    have hle := m_c_le (le_of_lt hk) hB H c.2 (σ * u)
    have hsq : k * (σ * u) ^ 2 = k * σ ^ 2 * u ^ 2 := by ring
    linarith
  · exact (integrable_sq_stdGauss.const_mul (k * σ ^ 2)).add (integrable_const (8 + 2 * B ^ 2))
  · refine Filter.Eventually.of_forall (fun u => ?_)
    exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_m_c_code hk hB H (σ * u)))

/-- Section 2.2 Headline Theorem: for `k > 0` and `B ≥ 0`, the value functional `M_val k σ B H`
attains its minimum on the compact code cube `CodeCube`. -/
theorem exists_minimizing_code {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (σ H : ℝ) :
    ∃ c ∈ CodeCube, IsMinOn (M_val k σ B H) CodeCube c :=
  isCompact_codeCube.exists_isMinOn codeCube_nonempty (continuousOn_M_val hk hB σ H)

end Witsenhausen
