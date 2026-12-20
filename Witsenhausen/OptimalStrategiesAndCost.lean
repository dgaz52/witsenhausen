module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.Compactness
public import Witsenhausen.OptimalExistence
public import Witsenhausen.FiniteTables
public import Witsenhausen.Theorem2_1
public import Witsenhausen.CodeDiscretization
public import Witsenhausen.BinaryTreeSelection
public import Witsenhausen.GridTable

@[expose] public section


/-!
# Optimal strategies and cost in Witsenhausen's counterexample

The theorem optimal_strategies_and_cost uses the additive control convention.
The definitions use classical choice and do not certify executable code.
See David Ganz, *Optimal strategies and exact costs in Witsenhausen's
counterexample*, Theorem 2.1.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Additive controls -/

/-- Admissibility in the additive control convention:
`x₁ = x₀ + u₁(x₀)`, `z₂ = x₁ + v`, `x₂ = x₁ + u₂(z₂)`, with `x₀ ~ N(0, σ²)` and `v ~ N(0, 1)`. -/
def controlAdmissible (σ : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  Measurable u₁ ∧ Measurable u₂ ∧
  Integrable (fun u => (u₁ (σ * u)) ^ 2) stdGauss ∧
  Integrable (fun p : ℝ × ℝ =>
    (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) stdGaussProd

/-- Expected cost in the additive control convention:
`E[k u₁(x₀)² + (x₁ + u₂(x₁ + v))²]`. -/
noncomputable def controlCost (k σ : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (k * (u₁ (σ * p.1)) ^ 2 +
      (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd

/-- Minimum expected cost in the additive control convention. -/
noncomputable def controlMinCost (k σ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ u₁ u₂, controlAdmissible σ u₁ u₂ ∧ controlCost k σ u₁ u₂ = c }

/-- Admissibility equivalence between control convention `(u₁, u₂)` and state/estimator
convention `(f(x) = x + u₁(x), g(y) = -u₂(y))`. -/
theorem controlAdmissible_iff (σ : ℝ) (u₁ u₂ : ℝ → ℝ) :
    controlAdmissible σ u₁ u₂ ↔ Admissible σ (fun x => x + u₁ x) (fun y => -u₂ y) := by
  unfold controlAdmissible Admissible
  have h1 : (fun u : ℝ => (σ * u + u₁ (σ * u) - σ * u) ^ 2) = fun u => (u₁ (σ * u)) ^ 2 := by
    ext u; ring
  have h2 :
      (fun p : ℝ × ℝ =>
        (σ * p.1 + u₁ (σ * p.1) - -u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) =
      fun p : ℝ × ℝ =>
        (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2 := by
    ext p; ring
  rw [h1, h2]
  constructor
  · rintro ⟨hu₁, hu₂, hi₁, hi₂⟩
    exact ⟨measurable_id.add hu₁, hu₂.neg, hi₁, hi₂⟩
  · rintro ⟨hf, hg, hi₁, hi₂⟩
    refine ⟨?_, ?_, hi₁, hi₂⟩
    · have : u₁ = fun x => (x + u₁ x) - x := by ext x; ring
      rw [this]
      exact hf.sub measurable_id
    · have : u₂ = fun y => -(-u₂ y) := by ext y; ring
      rw [this]
      exact hg.neg

/-- Cost equivalence between control convention `(u₁, u₂)` and state/estimator convention. -/
theorem controlCost_eq_witsCost (k σ : ℝ) (u₁ u₂ : ℝ → ℝ) :
    controlCost k σ u₁ u₂ = witsCost k σ (fun x => x + u₁ x) (fun y => -u₂ y) := by
  unfold controlCost witsCost costIntegrand
  congr 1
  ext p
  ring

/-- Minimum cost equivalence: `controlMinCost k σ = JStar k σ`. -/
theorem controlMinCost_eq_JStar (k σ : ℝ) :
    controlMinCost k σ = JStar k σ := by
  unfold controlMinCost JStar
  congr 1
  ext c
  constructor
  · rintro ⟨u₁, u₂, hadm, rfl⟩
    exact ⟨fun x => x + u₁ x, fun y => -u₂ y,
      (controlAdmissible_iff σ u₁ u₂).mp hadm,
      (controlCost_eq_witsCost k σ u₁ u₂).symm⟩
  · rintro ⟨f, g, hadm, rfl⟩
    refine ⟨fun x => f x - x, fun y => -g y, ?_, ?_⟩
    · rw [controlAdmissible_iff]
      have hf : (fun x => x + (f x - x)) = f := by ext x; ring
      have hg : (fun y => - -g y) = g := by ext y; ring
      rwa [hf, hg]
    · rw [controlCost_eq_witsCost]
      have hf : (fun x => x + (f x - x)) = f := by ext x; ring
      have hg : (fun y => - -g y) = g := by ext y; ring
      rw [hf, hg]

/-! ### Section 2: Divergence of Stage Parameters and Concrete Finite-Rule Sequence -/

/-- `stageEta p = 2^(-p) / 32 → 0` as `p → ∞`. -/
lemma tendsto_stageEta_zero : Tendsto stageEta atTop (𝓝 0) := by
  have hpow : Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiv : Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p / 32) atTop (𝓝 (0 / 32)) :=
    hpow.div_const 32
  rw [zero_div] at hdiv
  refine hdiv.congr (fun p => ?_)
  unfold stageEta
  rw [two_zpow_neg_nat]

/-- For `k > 0, σ > 0`, the truncation radius `stageR k σ p → ∞` as `p → ∞`. -/
theorem tendsto_stageR_atTop {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    Tendsto (stageR k σ) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  have hpos : 0 < 36 * Real.exp (-((N : ℝ) ^ 2) / 4) := by positivity
  have hev : ∀ᶠ p in atTop, stageEta p < 36 * Real.exp (-((N : ℝ) ^ 2) / 4) :=
    tendsto_stageEta_zero.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P, hP⟩ := hev
  refine ⟨P, fun p hp => ?_⟩
  have htail := stageR_T_tail_lt_eta hk hσ p
  have hpref : (36 : ℝ) ≤ 3 * k * σ ^ 2 + 2 * DParam σ + 54 * (stageT k σ p : ℝ) ^ 2 +
      6 * (BParam σ : ℝ) ^ 2 + 36 := by
    have hD := DParam_pos σ
    have hnn : 0 ≤ 3 * k * σ ^ 2 + 2 * DParam σ + 54 * (stageT k σ p : ℝ) ^ 2 +
        6 * (BParam σ : ℝ) ^ 2 := by positivity
    linarith
  have h36 : 36 * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) < stageEta p := by
    calc 36 * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4)
        ≤ (3 * k * σ ^ 2 + 2 * DParam σ + 54 * (stageT k σ p : ℝ) ^ 2 +
            6 * (BParam σ : ℝ) ^ 2 + 36) * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) :=
          mul_le_mul_of_nonneg_right hpref (le_of_lt (Real.exp_pos _))
      _ < stageEta p := htail
  have hlt : 36 * Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) <
      36 * Real.exp (-((N : ℝ) ^ 2) / 4) := lt_trans h36 (hP p hp)
  have hexp_lt : Real.exp (-((stageR k σ p : ℝ) ^ 2) / 4) < Real.exp (-((N : ℝ) ^ 2) / 4) := by
    linarith
  have harg_lt : -((stageR k σ p : ℝ) ^ 2) / 4 < -((N : ℝ) ^ 2) / 4 :=
    Real.exp_lt_exp.mp hexp_lt
  have hsq_lt : (N : ℝ) ^ 2 < (stageR k σ p : ℝ) ^ 2 := by linarith
  have hreal_lt : (N : ℝ) < (stageR k σ p : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (stageR k σ p)]
  have hnat_lt : N < stageR k σ p := by exact_mod_cast hreal_lt
  exact le_of_lt hnat_lt

/-- For `k > 0, σ > 0`, the Taylor order `stageM k σ p → ∞` as `p → ∞`. -/
theorem tendsto_stageM_atTop {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    Tendsto (stageM k σ) atTop atTop := by
  refine tendsto_atTop_mono (fun p => ?_) (tendsto_stageR_atTop hk hσ)
  have hRS : stageR k σ p ≤ stageS k σ p := by
    unfold stageS
    omega
  have hSM : stageS k σ p ≤ stageM k σ p := by
    have hge := stageM_ge k σ p
    have hS_nn : (0 : ℝ) ≤ (stageS k σ p : ℝ) := Nat.cast_nonneg _
    have hreal : (stageS k σ p : ℝ) ≤ (stageM k σ p : ℝ) := by nlinarith
    exact_mod_cast hreal
  exact le_trans hRS hSM

/-- For `k > 0, σ > 0`, the bit depth `stageL k σ p → ∞` as `p → ∞`. -/
theorem tendsto_stageL_atTop {k σ : ℝ} (_hk : 0 < k) (_hσ : 0 < σ) :
    Tendsto (stageL k σ) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (N : ℤ)) := by positivity
  have hev : ∀ᶠ p in atTop, stageEta p < (2 : ℝ) ^ (1 - (N : ℤ)) :=
    tendsto_stageEta_zero.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P, hP⟩ := hev
  refine ⟨P, fun p hp => ?_⟩
  have herr := stageM_L_err_lt_eta k σ p
  have hW_ge1 : (1 : ℝ) ≤ (stageW k σ p : ℝ) := by exact_mod_cast stageW_pos k σ p
  have hb0_le1 : stageB0 k σ p ≤ 1 := by
    unfold stageB0 denomFloor
    apply Real.exp_le_one_iff.mpr
    have hH : (0 : ℝ) ≤ (HParam σ : ℝ) := HParam_nonneg σ
    have hS : (0 : ℝ) ≤ |(stageS k σ p : ℝ)| := abs_nonneg _
    nlinarith
  have hb0_inv_ge1 : 1 ≤ (stageB0 k σ p)⁻¹ :=
    one_le_inv₀ (stageB0_pos k σ p) |>.mpr hb0_le1
  have hK_ge1 : 1 ≤ stageK k σ p := stageK_ge_one k σ p
  have hC_ge1 : 1 ≤ stageC k σ p := by
    unfold stageC
    have h1 : 0 ≤ stageK k σ p * (stageB0 k σ p)⁻¹ ^ 2 := by positivity
    linarith
  have h2WC : 1 ≤ 2 * (stageW k σ p : ℝ) * stageC k σ p := by nlinarith
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (stageL k σ p : ℤ)) := by positivity
  have hinner_ge : (2 : ℝ) ^ (1 - (stageL k σ p : ℤ)) ≤
      2 * ((stageM k σ p : ℝ) + 2) * (1 / 2 : ℝ) ^ stageM k σ p +
        stageK k σ p * (2 : ℝ) ^ (1 - (stageL k σ p : ℤ)) := by
    have hterm1 : 0 ≤ 2 * ((stageM k σ p : ℝ) + 2) * (1 / 2 : ℝ) ^ stageM k σ p := by positivity
    nlinarith
  have hle_eta : (2 : ℝ) ^ (1 - (stageL k σ p : ℤ)) < stageEta p := by
    calc (2 : ℝ) ^ (1 - (stageL k σ p : ℤ))
        ≤ 1 * (2 : ℝ) ^ (1 - (stageL k σ p : ℤ)) := by linarith
      _ ≤ (2 * (stageW k σ p : ℝ) * stageC k σ p) *
            (2 * ((stageM k σ p : ℝ) + 2) * (1 / 2 : ℝ) ^ stageM k σ p +
              stageK k σ p * (2 : ℝ) ^ (1 - (stageL k σ p : ℤ))) :=
          mul_le_mul h2WC hinner_ge hpow_nn (by positivity)
      _ < stageEta p := herr
  have hlt : (2 : ℝ) ^ (1 - (stageL k σ p : ℤ)) < (2 : ℝ) ^ (1 - (N : ℤ)) :=
    lt_trans hle_eta (hP p hp)
  have hz_lt : (1 : ℤ) - (stageL k σ p : ℤ) < 1 - (N : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  omega

/-- The finite set of all dyadic rectangles `RectIdx m l` is nonempty. -/
lemma rectIdx_univ_nonempty (m l : ℕ) :
    (Finset.univ : Finset (RectIdx m l)).Nonempty :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos l⟩, Finset.mem_univ _⟩

/-- Stage `p` rational minimum table score `v_p ∈ ℚ` (`0` at `p = 0`). -/
noncomputable def vRat (k σ : ℝ) (p : ℕ) : ℚ :=
  if p = 0 then 0
  else
    (Finset.univ : Finset (RectIdx (stageM k σ p) (stageL k σ p))).inf'
      (rectIdx_univ_nonempty (stageM k σ p) (stageL k σ p))
      (tableScore k σ p)

/-- Real cast of `vRat k σ p` equals `minTableScore` for `p ≥ 1`. -/
lemma vRat_cast_eq_minTableScore (k σ : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (vRat k σ p : ℝ) =
      minTableScore (Finset.univ : Finset (RectIdx (stageM k σ p) (stageL k σ p)))
        (rectIdx_univ_nonempty (stageM k σ p) (stageL k σ p))
        (fun r => (tableScore k σ p r : ℝ)) := by
  have hp0 : p ≠ 0 := by omega
  unfold vRat minTableScore
  simp only [hp0, ↓reduceIte]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro r hr
    exact Rat.cast_le.mpr (Finset.inf'_le (tableScore k σ p) hr)
  · obtain ⟨r₀, hr₀, hmin⟩ := Finset.exists_mem_eq_inf'
      (rectIdx_univ_nonempty (stageM k σ p) (stageL k σ p)) (tableScore k σ p)
    rw [hmin]
    exact Finset.inf'_le (fun r => (tableScore k σ p r : ℝ)) hr₀

/-- Map an infinite bit string `s : ℕ → Bool` to its stage-`p` dyadic rectangle index. -/
noncomputable def stringToRect (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) :
    RectIdx (stageM k σ p) (stageL k σ p) :=
  fun j => ⟨prefixVal (stageL k σ p) (bitAt s j.val), prefixVal_lt _ _⟩

/-- The rectangle representative code of `stringToRect k σ p s` equals `stageRepCode`. -/
theorem repCode_stringToRect_eq (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) :
    repCode (stageM k σ p) (stageL k σ p) (stringToRect k σ p s) =
      stageRepCode (stageM k σ p) (stageL k σ p) s := by
  ext j
  unfold repCode stageRepCode stringToRect repCoord dyadicMidpoint
  by_cases hj : j < stageM k σ p + 1
  · have hj' : j ≤ stageM k σ p := Nat.lt_succ_iff.mp hj
    simp only [hj, hj', ↓reduceDIte, ↓reduceIte]
  · have hj' : ¬ j ≤ stageM k σ p := by omega
    simp only [hj, hj', ↓reduceDIte, ↓reduceIte]

/-- Every decoded bit string lies in its stage-`p` dyadic rectangle `stringToRect k σ p s`. -/
theorem inRect_stringToRect (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) :
    inRect (stageM k σ p) (stageL k σ p) (stringToCode s) (stringToRect k σ p s) := by
  intro j
  rw [repCode_stringToRect_eq]
  unfold stringToCode stageRepCode
  have hj : j.val ≤ stageM k σ p := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceIte]
  exact abs_bitsToReal_sub_dyadicMidpoint (stageL k σ p) (bitAt s j.val)

/-- Stage-`p` finite-table passing predicate on bit strings `s : ℕ → Bool`. -/
def stageTest (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) : Prop :=
  if p = 0 then True
  else (tableScore k σ p (stringToRect k σ p s) : ℝ) ≤ (vRat k σ p : ℝ) + 8 * stageEta p

/-- Finite prefix horizon `stageHorizon k σ p` sufficient to determine `stageTest k σ p`. -/
noncomputable def stageHorizon (k σ : ℝ) (p : ℕ) : ℕ :=
  if p = 0 then 0
  else
    ((Finset.range (stageM k σ p + 1)).sup fun j =>
      (Finset.range (stageL k σ p)).sup fun r => Nat.pair j r) + 1

/-- `stageTest k σ p` depends only on the first `stageHorizon k σ p` bits of `s`. -/
theorem stageTest_depends_on_prefix (k σ : ℝ) (p : ℕ) (s₁ s₂ : ℕ → Bool)
    (h : ∀ i < stageHorizon k σ p, s₁ i = s₂ i) :
    stageTest k σ p s₁ ↔ stageTest k σ p s₂ := by
  unfold stageTest
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hrect : stringToRect k σ p s₁ = stringToRect k σ p s₂ := by
      funext j
      apply Fin.ext
      dsimp only [stringToRect]
      rw [prefixVal_eq_iff]
      intro r hr
      unfold bitAt
      have hlt : Nat.pair j.val r < stageHorizon k σ p := by
        unfold stageHorizon
        simp only [hp, ↓reduceIte]
        have h1 : Nat.pair j.val r ≤ (Finset.range (stageL k σ p)).sup (fun r => Nat.pair j.val r) :=
          Finset.le_sup (f := fun r => Nat.pair j.val r) (Finset.mem_range.mpr hr)
        have h2 : (Finset.range (stageL k σ p)).sup (fun r => Nat.pair j.val r) ≤
            (Finset.range (stageM k σ p + 1)).sup (fun j =>
              (Finset.range (stageL k σ p)).sup (fun r => Nat.pair j r)) :=
          Finset.le_sup (f := fun j => (Finset.range (stageL k σ p)).sup (fun r => Nat.pair j r))
            (Finset.mem_range.mpr j.isLt)
        omega
      exact h (Nat.pair j.val r) hlt
    rw [hrect]

/-- Master per-stage instantiation of `table_selection_theorem` for the concrete rational grid table. -/
lemma stage_table_selection {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) {p : ℕ} (hp : 1 ≤ p) :
    let v := (vRat k σ p : ℝ)
    let η := stageEta p
    (|v - JStar k σ| ≤ 4 * η ∧ |v - JStar k σ| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧
    (∀ cStar : ↥CodeCube, ∀ r : RectIdx (stageM k σ p) (stageL k σ p),
      M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) cStar.1 = JStar k σ →
      inRect (stageM k σ p) (stageL k σ p) cStar.1 r →
      (tableScore k σ p r : ℝ) ≤ v + 8 * η) ∧
    (∀ c : ↥CodeCube, ∀ r : RectIdx (stageM k σ p) (stageL k σ p),
      (tableScore k σ p r : ℝ) ≤ v + 8 * η →
      inRect (stageM k σ p) (stageL k σ p) c.1 r →
      M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c.1 ≤ JStar k σ + 16 * η) ∧
    (∀ r : RectIdx (stageM k σ p) (stageL k σ p),
      (tableScore k σ p r : ℝ) ≤ v + 8 * η →
      witsCost k σ (rowPolicy k σ p r)
        (g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)) ≤
        JStar k σ + 15 * η ∧
      witsCost k σ (rowPolicy k σ p r)
        (g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)) ≤
        JStar k σ + (2 : ℝ) ^ (-(p : ℤ))) := by
  have hB0 : 0 ≤ (BParam σ : ℝ) := BParam_nonneg σ
  have hinf : ∀ c : ↥CodeCube, JStar k σ ≤ M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c.1 :=
    fun c => JStar_le_M_val hk hB0 (HParam σ : ℝ) σ c.2
  have hatt : ∃ cStar : ↥CodeCube, M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) cStar.1 = JStar k σ := by
    obtain ⟨c0, hc0, hmin0⟩ := exists_minimizing_code hk hB0 σ (HParam σ : ℝ)
    exact ⟨⟨c0, hc0⟩, M_val_min_eq_JStar hk (le_of_lt hσ) (BParam_ge σ) (HParam_ge σ) hc0 hmin0⟩
  have hcover : ∀ c : ↥CodeCube,
      ∃ r ∈ (Finset.univ : Finset (RectIdx (stageM k σ p) (stageL k σ p))),
        inRect (stageM k σ p) (stageL k σ p) c.1 r := by
    intro c
    obtain ⟨r, hr⟩ := exists_inRect (stageM k σ p) (stageL k σ p) c.2
    exact ⟨r, Finset.mem_univ r, hr⟩
  have hrect_ne : ∀ r ∈ (Finset.univ : Finset (RectIdx (stageM k σ p) (stageL k σ p))),
      ∃ c : ↥CodeCube, inRect (stageM k σ p) (stageL k σ p) c.1 r := fun r _ =>
    ⟨⟨repCode _ _ r, repCode_mem_codeCube _ _ r⟩, inRect_repCode _ _ r⟩
  have hs_err : ∀ (c : ↥CodeCube) (r : RectIdx (stageM k σ p) (stageL k σ p)),
      r ∈ Finset.univ → inRect (stageM k σ p) (stageL k σ p) c.1 r →
      |(tableScore k σ p r : ℝ) - M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c.1| ≤ 4 * stageEta p :=
    fun c r _ hr => tableScore_approx_M_val hk hσ p c.2 hr
  have hrep_err : ∀ r ∈ (Finset.univ : Finset (RectIdx (stageM k σ p) (stageL k σ p))),
      witsCost k σ (rowPolicy k σ p r)
        (g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)) ≤
      (tableScore k σ p r : ℝ) + 3 * stageEta p :=
    fun r _ => (witsCost_rowPolicy_le hk hσ p r).2
  have hsel := table_selection_theorem
    (Finset.univ : Finset (RectIdx (stageM k σ p) (stageL k σ p)))
    (rectIdx_univ_nonempty (stageM k σ p) (stageL k σ p))
    (fun r => (tableScore k σ p r : ℝ))
    (fun r => witsCost k σ (rowPolicy k σ p r)
      (g_c (BParam σ : ℝ) (HParam σ : ℝ) (repCode (stageM k σ p) (stageL k σ p) r)))
    (fun c : ↥CodeCube => M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c.1)
    (JStar k σ)
    (fun c r => inRect (stageM k σ p) (stageL k σ p) c.1 r)
    p hinf hatt hcover hrect_ne hs_err hrep_err
  rw [← vRat_cast_eq_minTableScore k σ hp] at hsel
  refine ⟨hsel.1, ?_, ?_, ?_⟩
  · intro cStar r hcStar hr
    exact hsel.2.1 cStar r hcStar (Finset.mem_univ r) hr
  · intro c r hpass hr
    exact hsel.2.2.1 c r (Finset.mem_univ r) hpass hr
  · intro r hpass
    exact hsel.2.2.2 r (Finset.mem_univ r) hpass

/-- Existence of an infinite bit string passing `stageTest k σ p` for every `p : ℕ`. -/
theorem exists_passing_all_stageTest {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    ∃ s₀ : ℕ → Bool, ∀ p, stageTest k σ p s₀ := by
  obtain ⟨c0, hc0, hmin0⟩ := exists_minimizing_code hk (BParam_nonneg σ) σ (HParam σ : ℝ)
  have hM0 : M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) c0 = JStar k σ :=
    M_val_min_eq_JStar hk (le_of_lt hσ) (BParam_ge σ) (HParam_ge σ) hc0 hmin0
  obtain ⟨s₀, hs₀⟩ := exists_stringToCode c0 hc0
  refine ⟨s₀, fun p => ?_⟩
  unfold stageTest
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    refine (stage_table_selection hk hσ hp1).2.1
      ⟨stringToCode s₀, stringToCode_mem_codeCube s₀⟩ (stringToRect k σ p s₀) ?_
      (inRect_stringToRect k σ p s₀)
    simpa [hs₀] using hM0

/-- Lexicographically selected cumulative passing bit string at stage `p`. -/
noncomputable def selString (k σ : ℝ) (p : ℕ) : ℕ → Bool :=
  if h : 0 < k ∧ 0 < σ then
    lexSelect (stageHorizon k σ) (stageTest k σ)
      (stageTest_depends_on_prefix k σ)
      (exists_passing_all_stageTest h.1 h.2) p
  else fun _ => false

/-- Selected dyadic rectangle at stage `p`. -/
noncomputable def selRect (k σ : ℝ) (p : ℕ) : RectIdx (stageM k σ p) (stageL k σ p) :=
  stringToRect k σ p (selString k σ p)

/-- Concrete stage-`p` first-stage control strategy `u₁,p(x) = f_p(x) - x`. -/
noncomputable def u₁_seq (k σ : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  rowPolicy k σ p (selRect k σ p) x - x

/-- Concrete stage-`p` second-stage control strategy `u₂,p(y) = -g_{c_p}(y)`. -/
noncomputable def u₂_seq (k σ : ℝ) (p : ℕ) (y : ℝ) : ℝ :=
  -g_c (BParam σ : ℝ) (HParam σ : ℝ)
    (repCode (stageM k σ p) (stageL k σ p) (selRect k σ p)) y

/-- General topological lemma: if `F : X × ℝ → ℝ` is jointly continuous on `S × ℝ` and
`x_n → xStar` in `S`, then `y ↦ F (x_n n, y)` converges locally uniformly on `ℝ` to `y ↦ F (xStar, y)`. -/
lemma tendstoLocallyUniformly_of_continuousOn_prod {X : Type*} [TopologicalSpace X]
    {S : Set X} {F : X × ℝ → ℝ} (hF : ContinuousOn F (S ×ˢ Set.univ))
    {x_n : ℕ → X} {xStar : X} (hxn_mem : ∀ n, x_n n ∈ S) (hxStar_mem : xStar ∈ S)
    (hxn_tendsto : Tendsto x_n atTop (𝓝 xStar)) :
    TendstoLocallyUniformly (fun n y => F (x_n n, y)) (fun y => F (xStar, y)) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε y₀
  set K : Set ℝ := Set.Icc (y₀ - 1) (y₀ + 1)
  refine ⟨K, Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  have hlocal : ∀ y ∈ K,
      ∃ (U : Set X) (V : Set ℝ),
        U ∈ 𝓝 xStar ∧ IsOpen V ∧ y ∈ V ∧
        ∀ x ∈ U, x ∈ S → ∀ z ∈ V, |F (x, z) - F (xStar, y)| < ε / 2 := by
    intro y _
    have hmem_Ioo : Set.Ioo (F (xStar, y) - ε / 2) (F (xStar, y) + ε / 2) ∈
        𝓝 (F (xStar, y)) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hpre : F ⁻¹' Set.Ioo (F (xStar, y) - ε / 2) (F (xStar, y) + ε / 2) ∈
        𝓝[S ×ˢ Set.univ] (xStar, y) :=
      hF (xStar, y) ⟨hxStar_mem, Set.mem_univ y⟩ hmem_Ioo
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨U', hU', V', hV', hUV⟩
    rw [mem_nhdsWithin] at hU'
    rcases hU' with ⟨U, hU_open, hxStar_U, hU_sub⟩
    rw [nhdsWithin_univ, mem_nhds_iff] at hV'
    rcases hV' with ⟨V, hV_sub, hV_open, hy_V⟩
    refine ⟨U, V, hU_open.mem_nhds hxStar_U, hV_open, hy_V, fun x hxU hxS z hzV => ?_⟩
    have hioo : F (x, z) ∈ Set.Ioo (F (xStar, y) - ε / 2) (F (xStar, y) + ε / 2) :=
      hUV (Set.mk_mem_prod (hU_sub ⟨hxU, hxS⟩) (hV_sub hzV))
    rw [abs_lt]
    exact ⟨by linarith [hioo.1], by linarith [hioo.2]⟩
  choose U_of V_of hU_nhds hV_open hy_V hUV_bound using hlocal
  have hcov : K ⊆ ⋃ y : K, V_of y.1 y.2 := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hy_V y hy⟩
  obtain ⟨Ffin, hFfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun y : K => V_of y.1 y.2) (fun y => hV_open y.1 y.2) hcov
  have hU_inter : (⋂ y ∈ Ffin, U_of y.1 y.2) ∈ 𝓝 xStar :=
    (Filter.biInter_finset_mem Ffin).mpr (fun y _ => hU_nhds y.1 y.2)
  have hev : ∀ᶠ n in atTop, x_n n ∈ ⋂ y ∈ Ffin, U_of y.1 y.2 :=
    hxn_tendsto hU_inter
  filter_upwards [hev] with n hn z hzK
  have hz_cov := hFfin hzK
  simp only [Set.mem_iUnion] at hz_cov
  rcases hz_cov with ⟨y, hyF, hzVy⟩
  have hxn_Uy : x_n n ∈ U_of y.1 y.2 := by
    simp only [Set.mem_iInter] at hn
    exact hn y hyF
  have hxStar_Uy : xStar ∈ U_of y.1 y.2 := mem_of_mem_nhds (hU_nhds y.1 y.2)
  have h1 : |F (x_n n, z) - F (xStar, y.1)| < ε / 2 :=
    hUV_bound y.1 y.2 (x_n n) hxn_Uy (hxn_mem n) z hzVy
  have h2 : |F (xStar, z) - F (xStar, y.1)| < ε / 2 :=
    hUV_bound y.1 y.2 xStar hxStar_Uy hxStar_mem z hzVy
  rw [Real.dist_eq]
  have hdiff : F (xStar, z) - F (x_n n, z) =
      (F (xStar, z) - F (xStar, y.1)) - (F (x_n n, z) - F (xStar, y.1)) := by ring
  rw [hdiff]
  have htri := abs_sub (F (xStar, z) - F (xStar, y.1)) (F (x_n n, z) - F (xStar, y.1))
  linarith

/-- Locally uniform convergence of `-g_c B H (c_n n)` to `-g_c B H cStar` whenever
`c_n → cStar` in `CodeCube`. -/
lemma tendstoLocallyUniformly_neg_g_c (B H : ℝ)
    {c_n : ℕ → (ℕ → ℝ)} {cStar : ℕ → ℝ}
    (hcn_mem : ∀ n, c_n n ∈ CodeCube) (hcStar_mem : cStar ∈ CodeCube)
    (hcn_tendsto : Tendsto c_n atTop (𝓝 cStar)) :
    TendstoLocallyUniformly
      (fun n y => -g_c B H (c_n n) y) (fun y => -g_c B H cStar y) atTop :=
  tendstoLocallyUniformly_of_continuousOn_prod (continuousOn_g_c_prod B H).neg
    hcn_mem hcStar_mem hcn_tendsto

/-! ### Section 3: Modular Proofs of Parts (A)–(E) and Unconditional Master Theorem -/

/-- Helper: `selString k σ p` equals `lexSelect` for `k > 0, σ > 0`. -/
lemma selString_eq_lexSelect {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) :
    selString k σ p =
      lexSelect (stageHorizon k σ) (stageTest k σ)
        (stageTest_depends_on_prefix k σ)
        (exists_passing_all_stageTest hk hσ) p := by
  unfold selString
  simp [hk, hσ]

/-- Part (A): Rational cost approximation within `2^(-p)` for every `p ≥ 1`. -/
theorem vRat_approx_JStar {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) (hp : 1 ≤ p) :
    |(vRat k σ p : ℝ) - JStar k σ| ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
  (stage_table_selection hk hσ hp).1.2

/-- Part (C): Concrete near-optimal control strategies at every precision `p ≥ 1`. -/
theorem u_seq_near_optimal {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) (hp : 1 ≤ p) :
    controlAdmissible σ (u₁_seq k σ p) (u₂_seq k σ p) ∧
    controlCost k σ (u₁_seq k σ p) (u₂_seq k σ p) ≤
      JStar k σ + (2 : ℝ) ^ (-(p : ℤ)) := by
  have hpass : stageTest k σ p (selString k σ p) := by
    rw [selString_eq_lexSelect hk hσ p]
    exact lexSelect_mem_cumPass (stageHorizon k σ) (stageTest k σ)
      (stageTest_depends_on_prefix k σ) (exists_passing_all_stageTest hk hσ) p p le_rfl
  have hp0 : p ≠ 0 := by omega
  unfold stageTest at hpass
  simp only [hp0, ↓reduceIte] at hpass
  have hrow := witsCost_rowPolicy_le hk hσ p (selRect k σ p)
  have hcost_le := ((stage_table_selection hk hσ hp).2.2.2 (selRect k σ p) hpass).2
  have hf_eq : (fun x => x + u₁_seq k σ p x) = rowPolicy k σ p (selRect k σ p) := by
    ext x; unfold u₁_seq; ring
  have hg_eq : (fun y => -u₂_seq k σ p y) =
      g_c (BParam σ : ℝ) (HParam σ : ℝ)
        (repCode (stageM k σ p) (stageL k σ p) (selRect k σ p)) := by
    ext y; unfold u₂_seq; ring
  refine ⟨?_, ?_⟩
  · rw [controlAdmissible_iff, hf_eq, hg_eq]
    exact hrow.1
  · rw [controlCost_eq_witsCost, hf_eq, hg_eq]
    exact hcost_le

/-- Part (E): Complete binary-tree characterization of all optimal codes. -/
theorem stageTest_optimal_iff {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (s : ℕ → Bool) :
    M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) (stringToCode s) = JStar k σ ↔
      ∀ p, stageTest k σ p s := by
  have hB0 : 0 ≤ (BParam σ : ℝ) := BParam_nonneg σ
  constructor
  · intro hopt p
    unfold stageTest
    by_cases hp : p = 0
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      exact (stage_table_selection hk hσ (Nat.pos_of_ne_zero hp)).2.1
        ⟨stringToCode s, stringToCode_mem_codeCube s⟩ (stringToRect k σ p s) hopt
        (inRect_stringToRect k σ p s)
  · intro hall
    apply le_antisymm
    · have hbound : ∀ p : ℕ,
          M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) (stringToCode s) ≤
            JStar k σ + 16 * stageEta (p + 1) := by
        intro p
        have hp1 : 1 ≤ p + 1 := Nat.succ_pos p
        have hpass := hall (p + 1)
        unfold stageTest at hpass
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpass
        exact (stage_table_selection hk hσ hp1).2.2.1
          ⟨stringToCode s, stringToCode_mem_codeCube s⟩ (stringToRect k σ (p + 1) s)
          hpass (inRect_stringToRect k σ (p + 1) s)
      have htend : Tendsto (fun p : ℕ => JStar k σ + 16 * stageEta (p + 1)) atTop (𝓝 (JStar k σ)) := by
        have h1 : Tendsto (fun p : ℕ => stageEta (p + 1)) atTop (𝓝 0) :=
          (tendsto_add_atTop_iff_nat 1).mpr tendsto_stageEta_zero
        simpa using tendsto_const_nhds.add (h1.const_mul 16)
      exact ge_of_tendsto' htend hbound
    · exact JStar_le_M_val hk hB0 (HParam σ : ℝ) σ (stringToCode_mem_codeCube s)

/-- Part (D): Existence of exact optimal control strategies `(u₁*, u₂*)` as limits of
`(u₁_seq, u₂_seq)` pointwise outside a countable set, locally uniformly for `u₂`, and in `L²`. -/
theorem exists_optimal_limit_strategies {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    ∃ u₁Star u₂Star : ℝ → ℝ,
      controlAdmissible σ u₁Star u₂Star ∧
      controlCost k σ u₁Star u₂Star = JStar k σ ∧
      ({ x : ℝ | ¬ Filter.Tendsto (fun p => u₁_seq k σ p x) Filter.atTop (nhds (u₁Star x)) }).Countable ∧
      TendstoLocallyUniformly (u₂_seq k σ) u₂Star Filter.atTop ∧
      Filter.Tendsto
        (fun p => ∫ u, (u₁_seq k σ p (σ * u) - u₁Star (σ * u)) ^ 2 ∂stdGauss)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun p => ∫ q : ℝ × ℝ,
          (u₂_seq k σ p (σ * q.1 + u₁_seq k σ p (σ * q.1) + q.2) -
           u₂Star (σ * q.1 + u₁Star (σ * q.1) + q.2)) ^ 2 ∂stdGaussProd)
        Filter.atTop (nhds 0) := by
  have hB0 : 0 ≤ (BParam σ : ℝ) := BParam_nonneg σ
  obtain ⟨sStar, hstab_lex, hpass_all, _⟩ :=
    lexSelect_converges_to_passing_path (stageHorizon k σ) (stageTest k σ)
      (stageTest_depends_on_prefix k σ) (exists_passing_all_stageTest hk hσ)
  have hstab : ∀ h : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ i < h, selString k σ p i = sStar i := by
    intro h
    obtain ⟨N, hN⟩ := hstab_lex h
    exact ⟨N, fun p hp i hi => by rw [selString_eq_lexSelect hk hσ p]; exact hN p hp i hi⟩
  let cStar : ℕ → ℝ := stringToCode sStar
  have hcStar_mem : cStar ∈ CodeCube := stringToCode_mem_codeCube sStar
  have hcStar_val : M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) cStar = JStar k σ :=
    (stageTest_optimal_iff hk hσ sStar).mpr hpass_all
  have hcStar_min : IsMinOn (M_val k σ (BParam σ : ℝ) (HParam σ : ℝ)) CodeCube cStar := by
    intro c hc
    rw [hcStar_val]
    exact JStar_le_M_val hk hB0 (HParam σ : ℝ) σ hc
  let c_rep : ℕ → (ℕ → ℝ) := fun p => repCode (stageM k σ p) (stageL k σ p) (selRect k σ p)
  have hc_rep_mem : ∀ p, c_rep p ∈ CodeCube := fun p => repCode_mem_codeCube _ _ _
  have hc_rep_eq : ∀ p, c_rep p = stageRepCode (stageM k σ p) (stageL k σ p) (selString k σ p) :=
    fun p => repCode_stringToRect_eq k σ p (selString k σ p)
  have hc_rep_tendsto : Tendsto c_rep atTop (𝓝 cStar) := by
    have h := tendsto_stageRepCode_of_prefix_stabilizes hstab
      (tendsto_stageM_atTop hk hσ) (tendsto_stageL_atTop hk hσ)
    exact h.congr (fun p => (hc_rep_eq p).symm)
  let fStar : ℝ → ℝ := f_min k (BParam σ : ℝ) (HParam σ : ℝ) cStar
  let gStar : ℝ → ℝ := g_c (BParam σ : ℝ) (HParam σ : ℝ) cStar
  let u₁Star : ℝ → ℝ := fun x => fStar x - x
  let u₂Star : ℝ → ℝ := fun y => -gStar y
  let f_n : ℕ → (ℝ → ℝ) := fun p => rowPolicy k σ p (selRect k σ p)
  have hfn_approx : ∀ x : ℝ, ∀ᶠ p in atTop,
      Q_c k (BParam σ : ℝ) (HParam σ : ℝ) (c_rep p) x (f_n p x) ≤
        m_c k (BParam σ : ℝ) (HParam σ : ℝ) (c_rep p) x + 4 * stageEta p := by
    intro x
    have hev : ∀ᶠ p in atTop, Nat.ceil (|x| / σ) ≤ stageR k σ p :=
      (tendsto_stageR_atTop hk hσ).eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hev] with p hp
    have hx_le : |x| ≤ σ * (stageR k σ p : ℝ) := by
      have h1 : |x| / σ ≤ (Nat.ceil (|x| / σ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (|x| / σ) : ℝ) ≤ (stageR k σ p : ℝ) := by exact_mod_cast hp
      have h3 : |x| / σ ≤ (stageR k σ p : ℝ) := le_trans h1 h2
      have h4 := (div_le_iff₀ hσ).mp h3
      linarith
    exact rowPolicy_condLoss_le hk hσ p (selRect k σ p) hx_le
  have hε_nonneg : ∀ p : ℕ, 0 ≤ 4 * stageEta p := fun p => by linarith [stageEta_pos p]
  have hε_tendsto : Tendsto (fun p : ℕ => 4 * stageEta p) atTop (𝓝 0) := by
    simpa using tendsto_stageEta_zero.const_mul 4
  have hmaster := theorem_2_1_master hk hσ (BParam_ge σ) (HParam_ge σ)
    (Real.sqrt_nonneg ((DParam σ + 4) / k))
    (c_n := fun p => c_rep (p + 1)) (cStar := cStar)
    (fun p => hc_rep_mem (p + 1)) hcStar_mem hcStar_min
    ((tendsto_add_atTop_iff_nat 1).mpr hc_rep_tendsto)
    (vRat_approx_JStar hk hσ)
    (f_n := fun p => f_n (p + 1)) (ε := fun p => 4 * stageEta (p + 1))
    (fun p => measurable_rowPolicy k σ (p + 1) _)
    (fun p x => abs_rowPolicy_le hk hσ (Nat.succ_pos p) (selRect k σ (p + 1)) x)
    (fun p => hε_nonneg (p + 1))
    ((tendsto_add_atTop_iff_nat 1).mpr hε_tendsto)
    (fun x => (Filter.tendsto_add_atTop_nat 1).eventually (hfn_approx x))
  refine ⟨u₁Star, u₂Star, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [controlAdmissible_iff]
    have hf : (fun x => x + u₁Star x) = fStar := by ext x; dsimp only [u₁Star]; ring
    have hg : (fun y => -u₂Star y) = gStar := by ext y; dsimp only [u₂Star]; ring
    rw [hf, hg]
    exact hmaster.2.1.1
  · rw [controlCost_eq_witsCost]
    have hf : (fun x => x + u₁Star x) = fStar := by ext x; dsimp only [u₁Star]; ring
    have hg : (fun y => -u₂Star y) = gStar := by ext y; dsimp only [u₂Star]; ring
    rw [hf, hg]
    exact hmaster.2.1.2
  · have hsub : { x : ℝ | ¬ Filter.Tendsto (fun p => u₁_seq k σ p x) Filter.atTop (nhds (u₁Star x)) } ⊆
        { x : ℝ | f_min k (BParam σ : ℝ) (HParam σ : ℝ) cStar x <
          f_max k (BParam σ : ℝ) (HParam σ : ℝ) cStar x } := by
      intro x hx
      by_contra hnotlt
      have huniq : f_min k (BParam σ : ℝ) (HParam σ : ℝ) cStar x =
          f_max k (BParam σ : ℝ) (HParam σ : ℝ) cStar x :=
        le_antisymm (f_min_le_f_max hk hB0 (HParam σ : ℝ) hcStar_mem x) (le_of_not_gt hnotlt)
      have htend_f : Tendsto (fun p => f_n p x) atTop (𝓝 (fStar x)) :=
        tendsto_approx_minimizer_of_unique hk hB0 (HParam σ : ℝ) x hc_rep_mem hcStar_mem
          hc_rep_tendsto hε_nonneg hε_tendsto (hfn_approx x) huniq
      have htend_u₁ : Tendsto (fun p => u₁_seq k σ p x) atTop (𝓝 (u₁Star x)) :=
        htend_f.sub tendsto_const_nhds
      exact hx htend_u₁
    exact (countable_tieSet hk hB0 (HParam σ : ℝ) hcStar_mem).mono hsub
  · exact tendstoLocallyUniformly_neg_g_c (BParam σ : ℝ) (HParam σ : ℝ)
      hc_rep_mem hcStar_mem hc_rep_tendsto
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact hmaster.2.2.1
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine hmaster.2.2.2.congr (fun p => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    have h1 : σ * q.1 + u₁_seq k σ (p + 1) (σ * q.1) + q.2 = f_n (p + 1) (σ * q.1) + q.2 := by
      dsimp only [u₁_seq, f_n]; ring
    have h2 : σ * q.1 + u₁Star (σ * q.1) + q.2 = fStar (σ * q.1) + q.2 := by
      dsimp only [u₁Star]; ring
    rw [h1, h2]
    rfl

/-- **Optimal strategies and cost (Theorem 2.1 of David Ganz)**:
For every `k > 0` and `σ > 0`, with zero extra hypotheses:
- **(A)** `vRat k σ p` approximates `controlMinCost k σ` within `2^(-p)` for every `p ≥ 1`;
- **(B)** `controlMinCost k σ` is the exact sum of the absolutely convergent telescoping
  rational series `vRat k σ 1 + ∑' p, (vRat k σ (p + 2) - vRat k σ (p + 1))`;
- **(C)** `(u₁_seq k σ p, u₂_seq k σ p)` is admissible and `2^(-p)`-optimal at every `p ≥ 1`;
- **(D)** There exist globally optimal strategies `(u₁Star, u₂Star)` such that `u₁_seq → u₁Star`
  pointwise outside a countable set, `u₂_seq → u₂Star` locally uniformly on `ℝ`, and both
  realized controls converge in `L²` on the coupled Gaussian space `(U, V)`;
- **(E)** A bit string `s : ℕ → Bool` represents an optimal code (`M_val = controlMinCost`)
  if and only if `s` passes `stageTest k σ p` at every stage `p : ℕ`. -/
theorem optimal_strategies_and_cost {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    -- (A) Rational cost approximation within 2^{-p}
    (∀ p, 1 ≤ p → |(vRat k σ p : ℝ) - controlMinCost k σ| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧
    -- (B) Exact minimum expected cost as an absolutely convergent series
    Summable (fun p : ℕ => |(vRat k σ (p + 2) : ℝ) - (vRat k σ (p + 1) : ℝ)|) ∧
    (vRat k σ 1 : ℝ) + ∑' p : ℕ, ((vRat k σ (p + 2) : ℝ) - (vRat k σ (p + 1) : ℝ)) =
      controlMinCost k σ ∧
    -- (C) Concrete near-optimal control strategies at every precision p ≥ 1
    (∀ p, 1 ≤ p →
      controlAdmissible σ (u₁_seq k σ p) (u₂_seq k σ p) ∧
      controlCost k σ (u₁_seq k σ p) (u₂_seq k σ p) ≤
        controlMinCost k σ + (2 : ℝ) ^ (-(p : ℤ))) ∧
    -- (D) Exact optimal control strategies (u₁*, u₂*) as limits of (u₁_seq, u₂_seq)
    (∃ u₁Star u₂Star : ℝ → ℝ,
      controlAdmissible σ u₁Star u₂Star ∧
      controlCost k σ u₁Star u₂Star = controlMinCost k σ ∧
      ({ x : ℝ | ¬ Filter.Tendsto (fun p => u₁_seq k σ p x) Filter.atTop (nhds (u₁Star x)) }).Countable ∧
      TendstoLocallyUniformly (u₂_seq k σ) u₂Star Filter.atTop ∧
      Filter.Tendsto
        (fun p => ∫ u, (u₁_seq k σ p (σ * u) - u₁Star (σ * u)) ^ 2 ∂stdGauss)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun p => ∫ q : ℝ × ℝ,
          (u₂_seq k σ p (σ * q.1 + u₁_seq k σ p (σ * q.1) + q.2) -
           u₂Star (σ * q.1 + u₁Star (σ * q.1) + q.2)) ^ 2 ∂stdGaussProd)
        Filter.atTop (nhds 0)) ∧
    -- (E) Complete binary-tree characterization of ALL optimal codes
    (∀ s : ℕ → Bool,
      M_val k σ (BParam σ) (HParam σ) (stringToCode s) = controlMinCost k σ ↔
      ∀ p, stageTest k σ p s) := by
  rw [controlMinCost_eq_JStar]
  exact ⟨vRat_approx_JStar hk hσ,
    valueSeries_summable_abs (v := fun p => (vRat k σ p : ℝ)) (vRat_approx_JStar hk hσ),
    valueSeries_tsum_eq (v := fun p => (vRat k σ p : ℝ)) (vRat_approx_JStar hk hσ),
    u_seq_near_optimal hk hσ,
    exists_optimal_limit_strategies hk hσ,
    stageTest_optimal_iff hk hσ⟩

end Witsenhausen
