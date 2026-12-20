module

public import Witsenhausen.Core
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section


/-!
# Witsenhausen's Counterexample — Value Function and Charge Separation (Chapter 11)

This file formalizes Chapter 11 (*What the value determines about optimizers*) of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026):

1. **Theorem 11.1 (Part 1)**: Monotonicity, concavity, and `σ²`-Lipschitz regularity of
   `k ↦ JStar k σ` on `[0, ∞)`.
2. **Theorem 11.1 (Part 2)**: Optimal charge bounds, difference-quotient inequalities,
   antitonicity of optimal first charges, and uniqueness of both charges at every
   differentiability point `k > 0`.
3. **Section 11.1**: Near-optimal charge bracketing from three value evaluations.
4. **Section 11.2**: Expansion of `firstCharge` and the algebraic scaling identity combination.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Part 1: Monotonicity, Concavity, and `σ²`-Lipschitz Regularity of `k ↦ JStar k σ` -/

/-- Theorem 11.1 (monotonicity): `k ↦ JStar k σ` is nondecreasing on `[0, ∞)`. -/
theorem JStar_mono_k {k₁ k₂ σ : ℝ} (hk₁ : 0 ≤ k₁) (hle : k₁ ≤ k₂) :
    JStar k₁ σ ≤ JStar k₂ σ := by
  unfold JStar
  apply le_csInf (costSet_nonempty k₂ σ)
  rintro c ⟨f, g, hadm, rfl⟩
  calc JStar k₁ σ ≤ witsCost k₁ σ f g := JStar_le_witsCost hk₁ hadm
    _ = k₁ * firstCharge σ f + secondCharge σ f g := witsCost_eq_charges hadm
    _ ≤ k₂ * firstCharge σ f + secondCharge σ f g := by
        gcongr
        exact firstCharge_nonneg σ f
    _ = witsCost k₂ σ f g := (witsCost_eq_charges hadm).symm

/-- Theorem 11.1 (concavity): `k ↦ JStar k σ` is concave on `[0, ∞)`, being an infimum
of affine functions `k ↦ k * firstCharge σ f + secondCharge σ f g`. -/
theorem JStar_concaveOn_k (σ : ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun k => JStar k σ) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro k₁ hk₁ k₂ hk₂ a b ha hb hab
  simp only [Set.mem_Ici] at hk₁ hk₂
  simp only [smul_eq_mul]
  change a * JStar k₁ σ + b * JStar k₂ σ ≤
    sInf { c : ℝ | ∃ f g, Admissible σ f g ∧ witsCost (a * k₁ + b * k₂) σ f g = c }
  apply le_csInf (costSet_nonempty (a * k₁ + b * k₂) σ)
  rintro c ⟨f, g, hadm, rfl⟩
  have h1 : JStar k₁ σ ≤ witsCost k₁ σ f g := JStar_le_witsCost hk₁ hadm
  have h2 : JStar k₂ σ ≤ witsCost k₂ σ f g := JStar_le_witsCost hk₂ hadm
  have hcomb : witsCost (a * k₁ + b * k₂) σ f g =
      a * witsCost k₁ σ f g + b * witsCost k₂ σ f g := by
    rw [witsCost_eq_charges hadm, witsCost_eq_charges hadm, witsCost_eq_charges hadm]
    calc (a * k₁ + b * k₂) * firstCharge σ f + secondCharge σ f g
        = (a * k₁ + b * k₂) * firstCharge σ f + (a + b) * secondCharge σ f g := by
            rw [hab, one_mul]
      _ = a * (k₁ * firstCharge σ f + secondCharge σ f g) +
            b * (k₂ * firstCharge σ f + secondCharge σ f g) := by ring
  rw [hcomb]
  nlinarith

/-- Theorem 11.1 (one-sided Lipschitz bound): for `0 ≤ k₁ ≤ k₂`,
`JStar k₂ σ - JStar k₁ σ ≤ σ² * (k₂ - k₁)`. -/
theorem JStar_sub_le_sigma_sq {k₁ k₂ σ : ℝ} (hk₁ : 0 ≤ k₁) (hle : k₁ ≤ k₂) :
    JStar k₂ σ - JStar k₁ σ ≤ σ ^ 2 * (k₂ - k₁) := by
  rcases eq_or_lt_of_le hk₁ with rfl | hk₁_pos
  · rw [JStar_k_zero, sub_zero, sub_zero]
    have h := JStar_le_zero_cost (σ := σ) hle
    linarith
  · apply le_of_forall_pos_le_add
    intro δ hδ
    have hfac_pos : 0 < 1 + (k₂ - k₁) / k₁ := by
      have : 0 ≤ (k₂ - k₁) / k₁ := div_nonneg (sub_nonneg.mpr hle) (le_of_lt hk₁_pos)
      linarith
    set ε : ℝ := δ / (1 + (k₂ - k₁) / k₁) with hε_def
    have hε_pos : 0 < ε := div_pos hδ hfac_pos
    have hlt : JStar k₁ σ < JStar k₁ σ + ε := by linarith
    obtain ⟨c, ⟨f, g, hadm, rfl⟩, hclt⟩ :=
      (csInf_lt_iff (costSet_bddBelow hk₁) (costSet_nonempty k₁ σ)).mp hlt
    have hzero : JStar k₁ σ ≤ k₁ * σ ^ 2 := JStar_le_zero_cost hk₁
    have hsec : 0 ≤ secondCharge σ f g := secondCharge_nonneg σ f g
    have hcost1 : witsCost k₁ σ f g = k₁ * firstCharge σ f + secondCharge σ f g :=
      witsCost_eq_charges hadm
    have hcost2 : witsCost k₂ σ f g = witsCost k₁ σ f g + (k₂ - k₁) * firstCharge σ f := by
      rw [witsCost_eq_charges hadm, witsCost_eq_charges hadm]
      ring
    have hA : firstCharge σ f ≤ σ ^ 2 + ε / k₁ := by
      have hmul : k₁ * firstCharge σ f ≤ k₁ * (σ ^ 2 + ε / k₁) := by
        have hk1_ne : k₁ ≠ 0 := ne_of_gt hk₁_pos
        calc k₁ * firstCharge σ f ≤ k₁ * firstCharge σ f + secondCharge σ f g := by linarith
          _ = witsCost k₁ σ f g := hcost1.symm
          _ ≤ JStar k₁ σ + ε := le_of_lt hclt
          _ ≤ k₁ * σ ^ 2 + ε := by linarith
          _ = k₁ * (σ ^ 2 + ε / k₁) := by field_simp [hk1_ne]
      exact le_of_mul_le_mul_left hmul hk₁_pos
    have hk₂_nn : 0 ≤ k₂ := le_trans hk₁ hle
    have hJ2 : JStar k₂ σ ≤ witsCost k₂ σ f g := JStar_le_witsCost hk₂_nn hadm
    have hdiff_nn : 0 ≤ k₂ - k₁ := sub_nonneg.mpr hle
    have hmul_A : (k₂ - k₁) * firstCharge σ f ≤ (k₂ - k₁) * (σ ^ 2 + ε / k₁) :=
      mul_le_mul_of_nonneg_left hA hdiff_nn
    have hε_eq : ε + (k₂ - k₁) * (ε / k₁) = δ := by
      rw [hε_def]
      have hfac_ne : 1 + (k₂ - k₁) / k₁ ≠ 0 := ne_of_gt hfac_pos
      have hk1_ne : k₁ ≠ 0 := ne_of_gt hk₁_pos
      field_simp [hfac_ne, hk1_ne]
    linarith

/-- Theorem 11.1 (`σ²`-Lipschitz bound): for `k₁, k₂ ≥ 0`,
`|JStar k₂ σ - JStar k₁ σ| ≤ σ² * |k₂ - k₁|`. -/
theorem JStar_lipschitz_k {k₁ k₂ σ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    |JStar k₂ σ - JStar k₁ σ| ≤ σ ^ 2 * |k₂ - k₁| := by
  rcases le_total k₁ k₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (JStar_mono_k hk₁ hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
    exact JStar_sub_le_sigma_sq hk₁ hle
  · rw [abs_sub_comm, abs_sub_comm k₂ k₁,
        abs_of_nonneg (sub_nonneg.mpr (JStar_mono_k hk₂ hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
    exact JStar_sub_le_sigma_sq hk₂ hle

/-- Theorem 11.1 (`LipschitzOnWith` formulation): `k ↦ JStar k σ` is `σ²`-Lipschitz on `[0, ∞)`. -/
theorem JStar_lipschitzOnWith_k (σ : ℝ) :
    LipschitzOnWith (Real.toNNReal (σ ^ 2)) (fun k => JStar k σ) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro k₁ hk₁ k₂ hk₂
  simp only [Set.mem_Ici] at hk₁ hk₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sq_nonneg σ)]
  simpa only [abs_sub_comm] using JStar_lipschitz_k hk₁ hk₂

/-! ### Part 2: Optimal Pairs and Difference Quotient Inequalities -/

/-- A policy pair `(f, g)` is optimal at `(k, σ)` if it is admissible and attains `JStar k σ`. -/
def IsOptimal (k σ : ℝ) (f g : ℝ → ℝ) : Prop :=
  Admissible σ f g ∧ witsCost k σ f g = JStar k σ

/-- Any optimal pair at `k > 0` satisfies `firstCharge σ f ≤ σ²` (comparison with the zero pair). -/
theorem optimal_firstCharge_le_sigma_sq {k σ : ℝ} (hk : 0 < k) {f g : ℝ → ℝ}
    (hopt : IsOptimal k σ f g) :
    firstCharge σ f ≤ σ ^ 2 := by
  have hch := witsCost_eq_charges (k := k) hopt.1
  have hsec := secondCharge_nonneg σ f g
  have hzero := JStar_le_zero_cost (σ := σ) (le_of_lt hk)
  have hmul : k * firstCharge σ f ≤ k * σ ^ 2 := by linarith [hopt.2]
  exact le_of_mul_le_mul_left hmul hk

/-- Theorem 11.1 (difference quotient bounds): for `0 ≤ k`, `h > 0`, and optimal pairs
`(f₁, g₁)` at `k` and `(f₂, g₂)` at `k + h`,
`firstCharge σ f₂ ≤ (JStar (k + h) σ - JStar k σ) / h ≤ firstCharge σ f₁`. -/
theorem optimal_diff_quotient_bounds {k h σ : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hopt₁ : IsOptimal k σ f₁ g₁) (hopt₂ : IsOptimal (k + h) σ f₂ g₂) :
    firstCharge σ f₂ ≤ (JStar (k + h) σ - JStar k σ) / h ∧
    (JStar (k + h) σ - JStar k σ) / h ≤ firstCharge σ f₁ := by
  have hkh : 0 ≤ k + h := by linarith
  constructor
  · rw [le_div_iff₀ hh]
    have hle : JStar k σ ≤ witsCost k σ f₂ g₂ := JStar_le_witsCost hk hopt₂.1
    have hrel : witsCost (k + h) σ f₂ g₂ = witsCost k σ f₂ g₂ + h * firstCharge σ f₂ := by
      rw [witsCost_eq_charges hopt₂.1, witsCost_eq_charges hopt₂.1]; ring
    linarith [hopt₂.2]
  · rw [div_le_iff₀ hh]
    have hle : JStar (k + h) σ ≤ witsCost (k + h) σ f₁ g₁ := JStar_le_witsCost hkh hopt₁.1
    have hrel : witsCost (k + h) σ f₁ g₁ = witsCost k σ f₁ g₁ + h * firstCharge σ f₁ := by
      rw [witsCost_eq_charges hopt₁.1, witsCost_eq_charges hopt₁.1]; ring
    linarith [hopt₁.2]

/-- Theorem 11.1 (antitonicity of optimal first charges): for `0 ≤ k₁ < k₂`, any optimal pair
at `k₂` has first charge at most that of any optimal pair at `k₁`. -/
theorem optimal_firstCharge_antitone {k₁ k₂ σ : ℝ} (hk₁ : 0 ≤ k₁) (hlt : k₁ < k₂)
    {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hopt₁ : IsOptimal k₁ σ f₁ g₁) (hopt₂ : IsOptimal k₂ σ f₂ g₂) :
    firstCharge σ f₂ ≤ firstCharge σ f₁ := by
  have hh : 0 < k₂ - k₁ := sub_pos.mpr hlt
  have hopt₂' : IsOptimal (k₁ + (k₂ - k₁)) σ f₂ g₂ := by
    simpa [add_sub_cancel] using hopt₂
  have hb := optimal_diff_quotient_bounds hk₁ hh hopt₁ hopt₂'
  exact le_trans hb.1 hb.2

/-- Theorem 11.1 (uniqueness of optimal charges at differentiability points):
if `k ↦ JStar k σ` has derivative `d` at `k > 0`, then every optimal pair `(f, g)` at `(k, σ)`
has `firstCharge σ f = d` and `secondCharge σ f g = JStar k σ - k * d`. -/
theorem optimal_charges_unique_of_hasDerivAt {k d σ : ℝ} (hk : 0 < k)
    (hderiv : HasDerivAt (fun x => JStar x σ) d k)
    {f g : ℝ → ℝ} (hopt : IsOptimal k σ f g) :
    firstCharge σ f = d ∧ secondCharge σ f g = JStar k σ - k * d := by
  have hslope : Tendsto (fun t : ℝ => (JStar (k + t) σ - JStar k σ) / t) (𝓝[≠] 0) (𝓝 d) := by
    have h := hderiv.tendsto_slope_zero
    simpa [slope_def_field, div_eq_inv_mul] using h
  -- Upper bound: `d ≤ firstCharge σ f` via right-hand difference quotients `t → 0⁺`
  have hd_le : d ≤ firstCharge σ f := by
    have hright : Tendsto (fun t : ℝ => (JStar (k + t) σ - JStar k σ) / t) (𝓝[>] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (JStar (k + t) σ - JStar k σ) / t ≤ firstCharge σ f := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht
      rw [div_le_iff₀ ht]
      have hkt : 0 ≤ k + t := by linarith
      have hle : JStar (k + t) σ ≤ witsCost (k + t) σ f g := JStar_le_witsCost hkt hopt.1
      have hrel : witsCost (k + t) σ f g = witsCost k σ f g + t * firstCharge σ f := by
        rw [witsCost_eq_charges hopt.1, witsCost_eq_charges hopt.1]; ring
      linarith [hopt.2]
    exact le_of_tendsto hright hev
  -- Lower bound: `firstCharge σ f ≤ d` via left-hand difference quotients `t → 0⁻`
  have hle_d : firstCharge σ f ≤ d := by
    have hleft : Tendsto (fun t : ℝ => (JStar (k + t) σ - JStar k σ) / t) (𝓝[<] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_lt ht))
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 0, firstCharge σ f ≤ (JStar (k + t) σ - JStar k σ) / t := by
      have hIoo : Set.Ioo (-k) 0 ∈ 𝓝[<] (0 : ℝ) :=
        Ioo_mem_nhdsLT (neg_lt_zero.mpr hk)
      filter_upwards [hIoo] with t ht
      have hkt : 0 ≤ k + t := by linarith [ht.1]
      have ht_neg : t < 0 := ht.2
      rw [le_div_iff_of_neg ht_neg]
      have hle : JStar (k + t) σ ≤ witsCost (k + t) σ f g := JStar_le_witsCost hkt hopt.1
      have hrel : witsCost (k + t) σ f g = witsCost k σ f g + t * firstCharge σ f := by
        rw [witsCost_eq_charges hopt.1, witsCost_eq_charges hopt.1]; ring
      linarith [hopt.2]
    exact ge_of_tendsto hleft hev
  have hA : firstCharge σ f = d := le_antisymm hle_d hd_le
  refine ⟨hA, ?_⟩
  have hch := witsCost_eq_charges (k := k) hopt.1
  rw [hA] at hch
  linarith [hopt.2]

/-! ### Section 11.1: Near-Optimal Charge Bracketing -/

/-- Section 11.1 (near-optimal charge bracketing): if `(f, g)` is admissible and satisfies
`witsCost k σ f g ≤ JStar k σ + ε`, then for every `0 < h < k`,
`(JStar (k + h) σ - JStar k σ - ε) / h ≤ firstCharge σ f ≤ (JStar k σ - JStar (k - h) σ + ε) / h`. -/
theorem near_optimal_firstCharge_bounds {k h ε σ : ℝ} (hh : 0 < h) (hkh : h < k) (_hε : 0 ≤ ε)
    {f g : ℝ → ℝ} (hadm : Admissible σ f g) (hnear : witsCost k σ f g ≤ JStar k σ + ε) :
    (JStar (k + h) σ - JStar k σ - ε) / h ≤ firstCharge σ f ∧
    firstCharge σ f ≤ (JStar k σ - JStar (k - h) σ + ε) / h := by
  have hk_add : 0 ≤ k + h := by linarith
  have hk_sub : 0 ≤ k - h := by linarith
  constructor
  · rw [div_le_iff₀ hh]
    have hle : JStar (k + h) σ ≤ witsCost (k + h) σ f g := JStar_le_witsCost hk_add hadm
    have hrel : witsCost (k + h) σ f g = witsCost k σ f g + h * firstCharge σ f := by
      rw [witsCost_eq_charges hadm, witsCost_eq_charges hadm]; ring
    linarith
  · rw [le_div_iff₀ hh]
    have hle : JStar (k - h) σ ≤ witsCost (k - h) σ f g := JStar_le_witsCost hk_sub hadm
    have hrel : witsCost (k - h) σ f g = witsCost k σ f g - h * firstCharge σ f := by
      rw [witsCost_eq_charges hadm, witsCost_eq_charges hadm]; ring
    linarith

/-! ### Section 11.2: Scaling Identity Algebraic Combination and First-Charge Expansion -/

/-- Section 11.2 (algebraic combination): combining the scaling identity
`k * (E[XF] - E[F²]) = H - E[g'(Y)²]` with `A = σ² + E[F²] - 2 E[XF]` yields
`E[g'(Y)²] - (k / 2) * E[F²] = H + (k / 2) * (A - σ²)`. -/
theorem scaling_identity_combination (k σ EF2 EXF H A Eg'2 : ℝ)
    (hscale : k * (EXF - EF2) = H - Eg'2)
    (hA : A = σ ^ 2 + EF2 - 2 * EXF) :
    Eg'2 - (k / 2) * EF2 = H + (k / 2) * (A - σ ^ 2) := by
  rw [hA]
  linarith

/-- Section 11.2 (expansion of `firstCharge`): for any admissible pair `(f, g)`,
`firstCharge σ f = σ² + E[f(σU)²] - 2 E[(σU) f(σU)]`. -/
theorem firstCharge_expand {σ : ℝ} {f g : ℝ → ℝ} (hadm : Admissible σ f g) :
    firstCharge σ f =
      σ ^ 2 + (∫ u, (f (σ * u)) ^ 2 ∂stdGauss) - 2 * (∫ u, (σ * u) * f (σ * u) ∂stdGauss) := by
  have hf_meas : Measurable (fun u : ℝ => f (σ * u)) :=
    hadm.1.comp (measurable_const.mul measurable_id)
  have hx_meas : Measurable (fun u : ℝ => σ * u) := measurable_const.mul measurable_id
  have hint_x2 : Integrable (fun u : ℝ => σ ^ 2 * u ^ 2) stdGauss :=
    integrable_sq_stdGauss.const_mul (σ ^ 2)
  have hint_f2 : Integrable (fun u : ℝ => (f (σ * u)) ^ 2) stdGauss := by
    have hrhs : Integrable (fun u : ℝ => 2 * (f (σ * u) - σ * u) ^ 2 + 2 * (σ ^ 2 * u ^ 2)) stdGauss :=
      (hadm.2.2.1.const_mul 2).add (hint_x2.const_mul 2)
    refine hrhs.mono' (hf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f (σ * u) - 2 * (σ * u))]
  have hint_xf : Integrable (fun u : ℝ => (σ * u) * f (σ * u)) stdGauss := by
    have hrhs : Integrable (fun u : ℝ => σ ^ 2 * u ^ 2 + (f (σ * u)) ^ 2) stdGauss :=
      hint_x2.add hint_f2
    refine hrhs.mono' (hx_meas.mul hf_meas).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    have h1 : (σ * u) * f (σ * u) ≤ σ ^ 2 * u ^ 2 + (f (σ * u)) ^ 2 := by
      nlinarith [sq_nonneg (σ * u - f (σ * u))]
    have h2 : -((σ * u) * f (σ * u)) ≤ σ ^ 2 * u ^ 2 + (f (σ * u)) ^ 2 := by
      nlinarith [sq_nonneg (σ * u + f (σ * u))]
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hint_sum : Integrable (fun u : ℝ => σ ^ 2 * u ^ 2 + (f (σ * u)) ^ 2) stdGauss :=
    hint_x2.add hint_f2
  unfold firstCharge
  have heq : (fun u : ℝ => (f (σ * u) - σ * u) ^ 2) =
      fun u => (σ ^ 2 * u ^ 2 + (f (σ * u)) ^ 2) - 2 * ((σ * u) * f (σ * u)) := by
    ext u; ring
  rw [heq, integral_sub hint_sum (hint_xf.const_mul 2),
      integral_add hint_x2 hint_f2, integral_const_mul, integral_const_mul,
      integral_sq_stdGauss, mul_one]

end Witsenhausen
