module

public import Witsenhausen.Core
public import Witsenhausen.ValueSeries
public import Witsenhausen.PosteriorGaussian
public import Witsenhausen.Compactness
public import Witsenhausen.OptimalExistence
public import Witsenhausen.FiniteTables

@[expose] public section


/-!
# Witsenhausen's Counterexample — Theorem 2.1 End-to-End Assembly

This file closes **Theorem 2.1** of David Ganz,
*Optimal strategies and exact costs in Witsenhausen's counterexample*
(Hexagon 2612.02440v1, Dec 2026), Sections 2.2 and 2.5:

1. **Countability of the tie set for conditional minimizers (Sections 2.2 & 2.5)**:
   - `f_max`, `f_max_isMinOn`, `f_min_le_f_max`, `f_max_le_f_min_of_lt`
   - `countable_tieSet`: `{ x | f_min k B H c x < f_max k B H c x }.Countable`
   - `ae_unique_minimizer`: `∀ᵐ u ∂stdGauss, f_min k B H c (σ * u) = f_max k B H c (σ * u)`
2. **Pointwise convergence of approximate minimizers outside the tie set (Section 2.5)**:
   - `approx_minimizer_abs_le`: uniform bound `|t| ≤ 2|x| + √((8 + 2B² + e)/k)`
   - `approx_minimizer_clusterPt_isMinOn`: every cluster point minimizes `Q_c k B H c* x`
   - `tendsto_approx_minimizer_of_unique`: convergence `t_n → f_min k B H c* x` whenever
     `f_min k B H c* x = f_max k B H c* x`
3. **`L²` convergence of both realized controls on coupled `(U, V)` (Theorem 2.1)**:
   - `tendsto_firstAction_L2`: `E[((f_n(σU) - σU) - (f_min(σU) - σU))²] → 0`
   - `tendsto_secondAction_L2`: `E[(g_c(c_n)(f_n(σU) + V) - g_c(c*)(f_min(σU) + V))²] → 0`
4. **Master Theorem 2.1 Assembly**:
   - `theorem_2_1_master` and `theorem_2_1_from_tables`: exact absolutely convergent value series,
     global optimality of `(f_min k B H c*, g_c B H c*)`, and coupled `L²` convergence of both
     realized controls `(u₁, u₂)`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-! ### Section 1: Countability of the tie set for conditional minimizers (Sections 2.2 & 2.5) -/

/-- Largest global minimizer `f_max(x) = sup { t | t minimizes Q_c(x, ·) }`. -/
noncomputable def f_max (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sSup { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t }

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `f_max k B H c x` is a global minimizer of
`Q_c k B H c x`. -/
theorem f_max_isMinOn {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x : ℝ) :
    IsMinOn (Q_c k B H c x) Set.univ (f_max k B H c x) := by
  set S : Set ℝ := { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t }
  have hSne : S.Nonempty := exists_minimizer_Q_c hk hB H hc x
  have hSbdd : BddAbove S := by
    refine ⟨2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k), fun t ht => ?_⟩
    have habs : |t| ≤ 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) :=
      minimizer_abs_le hk (by positivity) (R_c_nonneg B H c) (R_c_zero_le hB H hc) ht
    exact (abs_le.mp habs).2
  have hcont : Continuous (Q_c k B H c x) := by
    unfold Q_c condLoss
    exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add
      (continuous_R_c_in_t hB H hc)
  have hSclosed : IsClosed S := by
    have hSeq : S = ⋂ y : ℝ, { t : ℝ | Q_c k B H c x t ≤ Q_c k B H c x y } := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, IsMinOn, IsMinFilter,
        Filter.eventually_principal, Set.mem_univ, forall_true_left]
    rw [hSeq]
    exact isClosed_iInter fun y => isClosed_le hcont continuous_const
  exact hSclosed.csSup_mem hSne hSbdd

/-- For `k > 0`, `B ≥ 0`, `c ∈ CodeCube`, `f_min k B H c x ≤ f_max k B H c x`. -/
theorem f_min_le_f_max {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) (x : ℝ) :
    f_min k B H c x ≤ f_max k B H c x := by
  have hSbdd : BddAbove { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t } := by
    refine ⟨2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k), fun t ht => ?_⟩
    have habs : |t| ≤ 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k) :=
      minimizer_abs_le hk (by positivity) (R_c_nonneg B H c) (R_c_zero_le hB H hc) ht
    exact (abs_le.mp habs).2
  exact le_csSup hSbdd (f_min_isMinOn hk hB H hc x)

/-- Cross-monotonicity of conditional minimizers: for `x₁ < x₂`, `f_max(x₁) ≤ f_min(x₂)`. -/
theorem f_max_le_f_min_of_lt {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) {x₁ x₂ : ℝ} (hlt : x₁ < x₂) :
    f_max k B H c x₁ ≤ f_min k B H c x₂ :=
  minimizer_mono hk (f_max_isMinOn hk hB H hc x₁) (f_min_isMinOn hk hB H hc x₂) hlt

/-- Sections 2.2 & 2.5: the tie set `{ x | f_min(x) < f_max(x) }` is countable. -/
theorem countable_tieSet {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    ({ x : ℝ | f_min k B H c x < f_max k B H c x }).Countable := by
  set T : Set ℝ := { x : ℝ | f_min k B H c x < f_max k B H c x }
  have hrat : ∀ x : T, ∃ q : ℚ, f_min k B H c x.1 < (q : ℝ) ∧ (q : ℝ) < f_max k B H c x.1 :=
    fun x => exists_rat_btwn x.2
  choose q_of hq_lo hq_hi using hrat
  have hinj : Function.Injective q_of := by
    intro x₁ x₂ heq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : f_max k B H c x₁.1 ≤ f_min k B H c x₂.1 :=
        f_max_le_f_min_of_lt hk hB H hc hlt
      have h1 : (q_of x₁ : ℝ) < f_max k B H c x₁.1 := hq_hi x₁
      have h2 : f_min k B H c x₂.1 < (q_of x₂ : ℝ) := hq_lo x₂
      rw [heq] at h1
      linarith
    · have hmono : f_max k B H c x₂.1 ≤ f_min k B H c x₁.1 :=
        f_max_le_f_min_of_lt hk hB H hc hgt
      have h1 : (q_of x₂ : ℝ) < f_max k B H c x₂.1 := hq_hi x₂
      have h2 : f_min k B H c x₁.1 < (q_of x₁ : ℝ) := hq_lo x₁
      rw [heq] at h2
      linarith
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- Every countable subset of `ℝ` has `stdGauss`-measure zero (since `stdGauss ≪ volume`). -/
lemma stdGauss_measure_zero_of_countable {s : Set ℝ} (hs : s.Countable) :
    stdGauss s = 0 := by
  rw [stdGauss_eq_withDensity]
  exact withDensity_absolutelyContinuous volume (gaussianPDF 0 1) (hs.measure_zero volume)

/-- Sections 2.2 & 2.5: for `σ ≠ 0`, the conditional minimizer of `Q_c k B H c (σ * u)` is unique
for `stdGauss`-almost every `u`. -/
theorem ae_unique_minimizer {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {c : ℕ → ℝ} (hc : c ∈ CodeCube) :
    ∀ᵐ u ∂stdGauss, f_min k B H c (σ * u) = f_max k B H c (σ * u) := by
  rw [ae_iff]
  have hsub : { u : ℝ | ¬ f_min k B H c (σ * u) = f_max k B H c (σ * u) } ⊆
      (fun u : ℝ => σ * u) ⁻¹' { x : ℝ | f_min k B H c x < f_max k B H c x } := by
    intro u hu
    exact lt_of_le_of_ne (f_min_le_f_max hk hB H hc (σ * u)) hu
  have hcount : ({ u : ℝ | ¬ f_min k B H c (σ * u) = f_max k B H c (σ * u) }).Countable :=
    ((countable_tieSet hk hB H hc).preimage (mul_right_injective₀ hσ)).mono hsub
  exact stdGauss_measure_zero_of_countable hcount

/-! ### Section 2: Pointwise convergence of approximate minimizers outside the tie set (Section 2.5) -/

/-- Uniform action bound for an `e`-approximate minimizer of `Q_c k B H c x`:
`|t| ≤ 2 |x| + √((8 + 2 B² + e) / k)`. -/
theorem approx_minimizer_abs_le {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H : ℝ)
    {c : ℕ → ℝ} (hc : c ∈ CodeCube) {x t e : ℝ} (he : 0 ≤ e)
    (happrox : Q_c k B H c x t ≤ m_c k B H c x + e) :
    |t| ≤ 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2 + e) / k) := by
  set D : ℝ := 8 + 2 * B ^ 2 + e
  have hD : 0 ≤ D := by positivity
  have hdk : 0 ≤ D / k := div_nonneg hD (le_of_lt hk)
  have hm_le : m_c k B H c x ≤ k * x ^ 2 + (8 + 2 * B ^ 2) :=
    m_c_le (le_of_lt hk) hB H hc x
  have hRt : 0 ≤ R_c B H c t := R_c_nonneg B H c t
  have hsq_k : k * (t - x) ^ 2 ≤ k * x ^ 2 + D := by
    unfold Q_c condLoss at happrox
    linarith
  have hsq : (t - x) ^ 2 ≤ x ^ 2 + D / k := by
    have h1 : (t - x) ^ 2 ≤ (k * x ^ 2 + D) / k := (le_div_iff₀ hk).mpr (by linarith)
    have h2 : (k * x ^ 2 + D) / k = x ^ 2 + D / k := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hk)]
    linarith
  have hsq_le : (t - x) ^ 2 ≤ (|x| + Real.sqrt (D / k)) ^ 2 := by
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

/-- Section 2.5: if `c_n → c*` in `CodeCube` and `t_n` are eventually `ε_n`-approximate minimizers
of `Q_c k B H (c_n n) x` with `ε_n → 0`, then every cluster point `t₀` of `t_n` is a global
minimizer of `Q_c k B H c* x`. -/
theorem approx_minimizer_clusterPt_isMinOn {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H x : ℝ)
    {c_n : ℕ → (ℕ → ℝ)} {cStar : ℕ → ℝ}
    (hcn_mem : ∀ n, c_n n ∈ CodeCube) (hcStar_mem : cStar ∈ CodeCube)
    (hcn_tendsto : Tendsto c_n atTop (𝓝 cStar))
    {t_n ε : ℕ → ℝ} (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ᶠ n in atTop, Q_c k B H (c_n n) x (t_n n) ≤ m_c k B H (c_n n) x + ε n)
    {t₀ : ℝ} (hclust : MapClusterPt t₀ atTop t_n) :
    IsMinOn (Q_c k B H cStar x) Set.univ t₀ := by
  let l : Filter ℕ := comap t_n (𝓝 t₀) ⊓ atTop
  have hl_neBot : l.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmem : (∅ : Set ℕ) ∈ l := by rw [hbot]; exact Filter.mem_bot
    rw [Filter.mem_inf_iff] at hmem
    rcases hmem with ⟨u, hu, v, hv, huv⟩
    rw [Filter.mem_comap] at hu
    rcases hu with ⟨w, hw, hwu⟩
    have : (𝓝 t₀ ⊓ map t_n atTop).NeBot := hclust
    have hne : (w ∩ t_n '' v).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem_inf hw (Filter.image_mem_map hv))
    rcases hne with ⟨_, hyw, n, hnv, rfl⟩
    have hn : n ∈ u ∩ v := ⟨hwu hyw, hnv⟩
    rw [← huv] at hn
    exact hn
  have ht_l : Tendsto t_n l (𝓝 t₀) := tendsto_comap.mono_left inf_le_left
  have hc_l : Tendsto c_n l (𝓝 cStar) := hcn_tendsto.mono_left inf_le_right
  have hε_l : Tendsto ε l (𝓝 0) := hε_tendsto.mono_left inf_le_right
  have hpair_l : Tendsto (fun n => (c_n n, t_n n)) l (𝓝[CodeCube ×ˢ Set.univ] (cStar, t₀)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hc_l.prodMk_nhds ht_l, Filter.Eventually.of_forall fun n => ⟨hcn_mem n, Set.mem_univ _⟩⟩
  have hR_l_comp :=
    (continuousOn_R_c_prod hB H (cStar, t₀) ⟨hcStar_mem, Set.mem_univ _⟩).tendsto.comp hpair_l
  have hR_l : Tendsto (fun n => R_c B H (c_n n) (t_n n)) l (𝓝 (R_c B H cStar t₀)) := hR_l_comp
  have hQ_l : Tendsto (fun n => Q_c k B H (c_n n) x (t_n n)) l (𝓝 (Q_c k B H cStar x t₀)) := by
    unfold Q_c condLoss
    exact (((ht_l.sub tendsto_const_nhds).pow 2).const_mul k).add hR_l
  have hc_within_l : Tendsto c_n l (𝓝[CodeCube] cStar) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hc_l, Filter.Eventually.of_forall hcn_mem⟩
  have hm_l_comp :=
    (continuousOn_m_c_code hk hB H x cStar hcStar_mem).tendsto.comp hc_within_l
  have hm_l : Tendsto (fun n => m_c k B H (c_n n) x) l (𝓝 (m_c k B H cStar x)) := hm_l_comp
  have hrhs_l : Tendsto (fun n => m_c k B H (c_n n) x + ε n) l (𝓝 (m_c k B H cStar x)) := by
    simpa [add_zero] using hm_l.add hε_l
  have happrox_l : ∀ᶠ n in l, Q_c k B H (c_n n) x (t_n n) ≤ m_c k B H (c_n n) x + ε n :=
    happrox.filter_mono inf_le_right
  have hle_m : Q_c k B H cStar x t₀ ≤ m_c k B H cStar x :=
    le_of_tendsto_of_tendsto hQ_l hrhs_l happrox_l
  intro s _
  have hm_le_s : m_c k B H cStar x ≤ Q_c k B H cStar x s :=
    csInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact Q_c_nonneg (le_of_lt hk) B H cStar x u⟩ ⟨s, rfl⟩
  exact le_trans hle_m hm_le_s

/-- Section 2.5: at any `x` outside the tie set (`f_min k B H c* x = f_max k B H c* x`),
any sequence of eventually `ε_n`-approximate minimizers `t_n` under `c_n → c*` converges to
`f_min k B H c* x`. -/
theorem tendsto_approx_minimizer_of_unique {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H x : ℝ)
    {c_n : ℕ → (ℕ → ℝ)} {cStar : ℕ → ℝ}
    (hcn_mem : ∀ n, c_n n ∈ CodeCube) (hcStar_mem : cStar ∈ CodeCube)
    (hcn_tendsto : Tendsto c_n atTop (𝓝 cStar))
    {t_n ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ᶠ n in atTop, Q_c k B H (c_n n) x (t_n n) ≤ m_c k B H (c_n n) x + ε n)
    (huniq : f_min k B H cStar x = f_max k B H cStar x) :
    Tendsto t_n atTop (𝓝 (f_min k B H cStar x)) := by
  set M : ℝ := 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2 + 1) / k)
  have hε_le1 : ∀ᶠ n in atTop, ε n ≤ 1 := by
    have hmem : Set.Iic (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (by norm_num)
    exact hε_tendsto hmem
  have hmem_Icc : ∀ᶠ n in atTop, t_n n ∈ Set.Icc (-M) M := by
    filter_upwards [happrox, hε_le1] with n hn hε1
    have habs : |t_n n| ≤ 2 * |x| + Real.sqrt ((8 + 2 * B ^ 2 + ε n) / k) :=
      approx_minimizer_abs_le hk hB H (hcn_mem n) (hε_nonneg n) hn
    have hsqrt_le : Real.sqrt ((8 + 2 * B ^ 2 + ε n) / k) ≤
        Real.sqrt ((8 + 2 * B ^ 2 + 1) / k) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (le_of_lt hk))
    exact abs_le.mp (le_trans habs (by linarith))
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem_Icc ?_
  intro t₀ _ hclust
  have hmin : IsMinOn (Q_c k B H cStar x) Set.univ t₀ :=
    approx_minimizer_clusterPt_isMinOn hk hB H x hcn_mem hcStar_mem hcn_tendsto hε_tendsto happrox hclust
  have hSbdd_below : BddBelow { t : ℝ | IsMinOn (Q_c k B H cStar x) Set.univ t } := by
    refine ⟨-(2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k)), fun t ht => ?_⟩
    exact (abs_le.mp (minimizer_abs_le hk (by positivity) (R_c_nonneg B H cStar)
      (R_c_zero_le hB H hcStar_mem) ht)).1
  have hSbdd_above : BddAbove { t : ℝ | IsMinOn (Q_c k B H cStar x) Set.univ t } := by
    refine ⟨2 * |x| + Real.sqrt ((8 + 2 * B ^ 2) / k), fun t ht => ?_⟩
    exact (abs_le.mp (minimizer_abs_le hk (by positivity) (R_c_nonneg B H cStar)
      (R_c_zero_le hB H hcStar_mem) ht)).2
  have hge : f_min k B H cStar x ≤ t₀ := csInf_le hSbdd_below hmin
  have hle : t₀ ≤ f_max k B H cStar x := le_csSup hSbdd_above hmin
  linarith

/-! ### Section 3: `L²` convergence of both realized controls on coupled `(U, V)` (Theorem 2.1) -/

/-- Theorem 2.1 (`L²` convergence of the first-stage control `u₁(X) = f(X) - X`):
if measurable encoders `f_n` satisfy a common linear envelope `|f_n(x)| ≤ 2|x| + C` and
converge `stdGauss`-a.e. to `f_min k B H c* (σ * u)`, then
`E[((f_n(σU) - σU) - (f_min(σU) - σU))²] → 0`. -/
theorem tendsto_firstAction_L2 {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H σ C : ℝ) (hC : 0 ≤ C)
    {cStar : ℕ → ℝ} (hcStar_mem : cStar ∈ CodeCube)
    {f_n : ℕ → (ℝ → ℝ)} (hfn_meas : ∀ n, Measurable (f_n n))
    (hfn_env : ∀ n x, |f_n n x| ≤ 2 * |x| + C)
    (hfn_ae : ∀ᵐ u ∂stdGauss,
      Tendsto (fun n => f_n n (σ * u)) atTop (𝓝 (f_min k B H cStar (σ * u)))) :
    Tendsto (fun n =>
      ∫ u : ℝ, ((f_n n (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u)) ^ 2 ∂stdGauss)
      atTop (𝓝 0) := by
  set C₀ : ℝ := Real.sqrt ((8 + 2 * B ^ 2) / k)
  set C₁ : ℝ := max C C₀
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hC₁ : 0 ≤ C₁ := le_trans hC (le_max_left _ _)
  have hfmin_meas : Measurable (f_min k B H cStar) := measurable_f_min hk hB H hcStar_mem
  have hfmin_env : ∀ x : ℝ, |f_min k B H cStar x| ≤ 2 * |x| + C₁ := fun x => by
    have h := minimizer_abs_le hk (by positivity) (R_c_nonneg B H cStar)
      (R_c_zero_le hB H hcStar_mem) (f_min_isMinOn hk hB H hcStar_mem x)
    linarith [le_max_right C C₀]
  have hbound_int : Integrable (fun u : ℝ => 32 * σ ^ 2 * u ^ 2 + 8 * C₁ ^ 2) stdGauss :=
    (integrable_sq_stdGauss.const_mul (32 * σ ^ 2)).add (integrable_const (8 * C₁ ^ 2))
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun n (u : ℝ) =>
      ((f_n n (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u)) ^ 2)
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := fun u : ℝ => 32 * σ ^ 2 * u ^ 2 + 8 * C₁ ^ 2)
    ?_ hbound_int ?_ ?_
  · simpa using htend
  · intro n
    have h1 : Measurable (fun u : ℝ => f_n n (σ * u) - σ * u) :=
      ((hfn_meas n).comp (measurable_const.mul measurable_id)).sub
        (measurable_const.mul measurable_id)
    have h2 : Measurable (fun u : ℝ => f_min k B H cStar (σ * u) - σ * u) :=
      (hfmin_meas.comp (measurable_const.mul measurable_id)).sub
        (measurable_const.mul measurable_id)
    exact ((h1.sub h2).pow_const 2).aestronglyMeasurable
  · intro n
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdiff_eq : (f_n n (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u) =
        f_n n (σ * u) - f_min k B H cStar (σ * u) := by ring
    rw [hdiff_eq]
    have h1 : |f_n n (σ * u)| ≤ 2 * |σ * u| + C₁ :=
      le_trans (hfn_env n (σ * u)) (by linarith [le_max_left C C₀])
    have h2 : |f_min k B H cStar (σ * u)| ≤ 2 * |σ * u| + C₁ := hfmin_env (σ * u)
    have habs : |f_n n (σ * u) - f_min k B H cStar (σ * u)| ≤ 4 * |σ * u| + 2 * C₁ := by
      have htri := abs_sub (f_n n (σ * u)) (f_min k B H cStar (σ * u))
      linarith
    have hsq1 : (f_n n (σ * u) - f_min k B H cStar (σ * u)) ^ 2 ≤ (4 * |σ * u| + 2 * C₁) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (4 * |σ * u| + 2 * C₁) ^ 2 ≤ 32 * σ ^ 2 * u ^ 2 + 8 * C₁ ^ 2 := by
      have hsu : |σ * u| ^ 2 = σ ^ 2 * u ^ 2 := by rw [sq_abs]; ring
      nlinarith [sq_nonneg (4 * |σ * u| - 2 * C₁)]
    linarith
  · filter_upwards [hfn_ae] with u hu
    have hsub : Tendsto (fun n => (f_n n (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u))
        atTop (𝓝 ((f_min k B H cStar (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u))) :=
      (hu.sub tendsto_const_nhds).sub tendsto_const_nhds
    simpa using hsub.pow 2

/-- Theorem 2.1 (`L²` convergence of the second-stage decoder `g_c(f(X) + V)` on coupled `(U, V)`):
if `c_n → c*` in `CodeCube` and measurable encoders `f_n` satisfy a common linear envelope
`|f_n(x)| ≤ 2|x| + C` and converge `stdGauss`-a.e. to `f_min k B H c* (σ * u)`, then
`E[(g_c(c_n)(f_n(σU) + V) - g_c(c*)(f_min(σU) + V))²] → 0`. -/
theorem tendsto_secondAction_L2 {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (H σ C : ℝ) (hC : 0 ≤ C)
    {c_n : ℕ → (ℕ → ℝ)} {cStar : ℕ → ℝ}
    (hcn_mem : ∀ n, c_n n ∈ CodeCube) (hcStar_mem : cStar ∈ CodeCube)
    (hcn_tendsto : Tendsto c_n atTop (𝓝 cStar))
    {f_n : ℕ → (ℝ → ℝ)} (hfn_meas : ∀ n, Measurable (f_n n))
    (hfn_env : ∀ n x, |f_n n x| ≤ 2 * |x| + C)
    (hfn_ae : ∀ᵐ u ∂stdGauss,
      Tendsto (fun n => f_n n (σ * u)) atTop (𝓝 (f_min k B H cStar (σ * u)))) :
    Tendsto (fun n =>
      ∫ p : ℝ × ℝ,
        (g_c B H (c_n n) (f_n n (σ * p.1) + p.2) -
          g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)) ^ 2 ∂stdGaussProd)
      atTop (𝓝 0) := by
  set C₀ : ℝ := Real.sqrt ((8 + 2 * B ^ 2) / k)
  set C₁ : ℝ := max C C₀
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hC₁ : 0 ≤ C₁ := le_trans hC (le_max_left _ _)
  have hfmin_meas : Measurable (f_min k B H cStar) := measurable_f_min hk hB H hcStar_mem
  have hgStar_meas : Measurable (g_c B H cStar) := (continuous_g_c_in_y B H hcStar_mem).measurable
  have hfmin_env : ∀ x : ℝ, |f_min k B H cStar x| ≤ 2 * |x| + C₁ := fun x => by
    have h := minimizer_abs_le hk (by positivity) (R_c_nonneg B H cStar)
      (R_c_zero_le hB H hcStar_mem) (f_min_isMinOn hk hB H hcStar_mem x)
    linarith [le_max_right C C₀]
  have hp1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) stdGaussProd :=
    integrable_sq_stdGauss.comp_fst stdGauss
  have hp2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) stdGaussProd :=
    integrable_sq_stdGauss.comp_snd stdGauss
  have hbound_int : Integrable (fun p : ℝ × ℝ =>
      192 * σ ^ 2 * p.1 ^ 2 + 48 * p.2 ^ 2 + 3 * (4 * C₁ + 2 * B) ^ 2) stdGaussProd :=
    ((hp1.const_mul (192 * σ ^ 2)).add (hp2.const_mul 48)).add (integrable_const _)
  have hfn_ae_prod : ∀ᵐ p : ℝ × ℝ ∂stdGaussProd,
      Tendsto (fun n => f_n n (σ * p.1)) atTop (𝓝 (f_min k B H cStar (σ * p.1))) :=
    Measure.quasiMeasurePreserving_fst.ae hfn_ae
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun n (p : ℝ × ℝ) =>
      (g_c B H (c_n n) (f_n n (σ * p.1) + p.2) -
        g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)) ^ 2)
    (f := fun _ : ℝ × ℝ => (0 : ℝ))
    (bound := fun p : ℝ × ℝ =>
      192 * σ ^ 2 * p.1 ^ 2 + 48 * p.2 ^ 2 + 3 * (4 * C₁ + 2 * B) ^ 2)
    ?_ hbound_int ?_ ?_
  · simpa using htend
  · intro n
    have hgn_meas : Measurable (g_c B H (c_n n)) :=
      (continuous_g_c_in_y B H (hcn_mem n)).measurable
    have hf1 : Measurable (fun p : ℝ × ℝ => f_n n (σ * p.1)) :=
      (hfn_meas n).comp (measurable_const.mul measurable_fst)
    have hf2 : Measurable (fun p : ℝ × ℝ => f_min k B H cStar (σ * p.1)) :=
      hfmin_meas.comp (measurable_const.mul measurable_fst)
    exact (((hgn_meas.comp (hf1.add measurable_snd)).sub
      (hgStar_meas.comp (hf2.add measurable_snd))).pow_const 2).aestronglyMeasurable
  · intro n
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hf1 : |f_n n (σ * p.1)| ≤ 2 * |σ * p.1| + C₁ :=
      le_trans (hfn_env n (σ * p.1)) (by linarith [le_max_left C C₀])
    have hf2 : |f_min k B H cStar (σ * p.1)| ≤ 2 * |σ * p.1| + C₁ := hfmin_env (σ * p.1)
    have hg1 : |g_c B H (c_n n) (f_n n (σ * p.1) + p.2)| ≤
        2 * |f_n n (σ * p.1) + p.2| + B := abs_clippedDecoder_le hB H _ _ _
    have hg2 : |g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)| ≤
        2 * |f_min k B H cStar (σ * p.1) + p.2| + B := abs_clippedDecoder_le hB H _ _ _
    have htri1 : |f_n n (σ * p.1) + p.2| ≤ |f_n n (σ * p.1)| + |p.2| := abs_add_le _ _
    have htri2 : |f_min k B H cStar (σ * p.1) + p.2| ≤ |f_min k B H cStar (σ * p.1)| + |p.2| :=
      abs_add_le _ _
    have htri_g : |g_c B H (c_n n) (f_n n (σ * p.1) + p.2) -
        g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)| ≤
        |g_c B H (c_n n) (f_n n (σ * p.1) + p.2)| +
        |g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)| := abs_sub _ _
    have hlin : |g_c B H (c_n n) (f_n n (σ * p.1) + p.2) -
        g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)| ≤
        8 * |σ * p.1| + 4 * |p.2| + (4 * C₁ + 2 * B) := by linarith
    have hsq1 : (g_c B H (c_n n) (f_n n (σ * p.1) + p.2) -
        g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)) ^ 2 ≤
        (8 * |σ * p.1| + 4 * |p.2| + (4 * C₁ + 2 * B)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlin 2
    have hsq2 : (8 * |σ * p.1| + 4 * |p.2| + (4 * C₁ + 2 * B)) ^ 2 ≤
        3 * (8 * |σ * p.1|) ^ 2 + 3 * (4 * |p.2|) ^ 2 + 3 * (4 * C₁ + 2 * B) ^ 2 := by
      nlinarith [sq_nonneg (8 * |σ * p.1| - 4 * |p.2|),
                 sq_nonneg (8 * |σ * p.1| - (4 * C₁ + 2 * B)),
                 sq_nonneg (4 * |p.2| - (4 * C₁ + 2 * B))]
    have h1 : |σ * p.1| ^ 2 = σ ^ 2 * p.1 ^ 2 := by rw [sq_abs]; ring
    have h2 : |p.2| ^ 2 = p.2 ^ 2 := sq_abs _
    nlinarith
  · filter_upwards [hfn_ae_prod] with p hp
    have hy_tendsto : Tendsto (fun n => f_n n (σ * p.1) + p.2) atTop
        (𝓝 (f_min k B H cStar (σ * p.1) + p.2)) :=
      hp.add tendsto_const_nhds
    have hpair : Tendsto (fun n => (c_n n, f_n n (σ * p.1) + p.2)) atTop
        (𝓝[CodeCube ×ˢ Set.univ] (cStar, f_min k B H cStar (σ * p.1) + p.2)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hcn_tendsto.prodMk_nhds hy_tendsto,
        Filter.Eventually.of_forall fun n => ⟨hcn_mem n, Set.mem_univ _⟩⟩
    have hg_tendsto_comp :=
      (continuousOn_g_c_prod B H (cStar, f_min k B H cStar (σ * p.1) + p.2)
        ⟨hcStar_mem, Set.mem_univ _⟩).tendsto.comp hpair
    have hg_tendsto : Tendsto (fun n => g_c B H (c_n n) (f_n n (σ * p.1) + p.2)) atTop
        (𝓝 (g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2))) := hg_tendsto_comp
    have hsub := hg_tendsto.sub
      (tendsto_const_nhds (x := g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2)))
    simpa using hsub.pow 2

/-! ### Section 4: Master Theorem 2.1 Assembly -/

/-- **MASTER THEOREM 2.1 (David Ganz, *Optimal strategies and exact costs in Witsenhausen's
counterexample*, Chapter 2)**:

For any `k > 0`, `σ > 0`, `B ≥ 2 + 2 σ`, `H ≥ 2 + 2 σ + 2 σ²`, suppose:
- `c* ∈ CodeCube` minimizes `M_val k σ B H` on `CodeCube` (guaranteed to exist by
  `exists_minimizing_code`);
- `c_n ∈ CodeCube` converges coordinatewise to `c*`;
- `v : ℕ → ℝ` satisfies `|v p - JStar k σ| ≤ 2^(-p)` for `p ≥ 1` (guaranteed by
  `table_selection_theorem`);
- `f_n : ℕ → (ℝ → ℝ)` is a sequence of measurable encoders with common linear envelope
  `|f_n n x| ≤ 2|x| + C` that are eventually `ε_n`-approximate minimizers of
  `Q_c k B H (c_n n) x` at each fixed `x` with `0 ≤ ε_n → 0`.

Then:
1. **Exact absolutely convergent value series**:
   `Summable (fun p => |v (p + 2) - v (p + 1)|)` and
   `v 1 + ∑' p, (v (p + 2) - v (p + 1)) = JStar k σ`;
2. **Global optimality of the limiting pair**:
   `IsOptimal k σ (f_min k B H c*) (g_c B H c*)`;
3. **Coupled `L²` convergence of both realized controls**:
   both `u₁,n(X) = f_n(X) - X` and `u₂,n(Y_n) = -g_c(c_n)(f_n(X) + V)` converge in `L²`
   to `u₁*(X) = f_min(X) - X` and `u₂*(Y*) = -g_c(c*)(f_min(X) + V)`. -/
theorem theorem_2_1_master {k σ B H C : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H) (hC : 0 ≤ C)
    {c_n : ℕ → (ℕ → ℝ)} {cStar : ℕ → ℝ}
    (hcn_mem : ∀ n, c_n n ∈ CodeCube) (hcStar_mem : cStar ∈ CodeCube)
    (hcStar_min : IsMinOn (M_val k σ B H) CodeCube cStar)
    (hcn_tendsto : Tendsto c_n atTop (𝓝 cStar))
    {v : ℕ → ℝ} (hv : ∀ p, 1 ≤ p → |v p - JStar k σ| ≤ (2 : ℝ) ^ (-(p : ℤ)))
    {f_n : ℕ → (ℝ → ℝ)} {ε : ℕ → ℝ}
    (hfn_meas : ∀ n, Measurable (f_n n))
    (hfn_env : ∀ n x, |f_n n x| ≤ 2 * |x| + C)
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hfn_approx : ∀ x : ℝ, ∀ᶠ n in atTop,
      Q_c k B H (c_n n) x (f_n n x) ≤ m_c k B H (c_n n) x + ε n) :
    (Summable (fun p : ℕ => |v (p + 2) - v (p + 1)|) ∧
      v 1 + ∑' p : ℕ, (v (p + 2) - v (p + 1)) = JStar k σ) ∧
    IsOptimal k σ (f_min k B H cStar) (g_c B H cStar) ∧
    (Tendsto (fun n =>
        ∫ u : ℝ, ((f_n n (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u)) ^ 2 ∂stdGauss)
        atTop (𝓝 0) ∧
     Tendsto (fun n =>
        ∫ p : ℝ × ℝ,
          ((-g_c B H (c_n n) (f_n n (σ * p.1) + p.2)) -
            (-g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2))) ^ 2 ∂stdGaussProd)
        atTop (𝓝 0)) := by
  have hB0 : 0 ≤ B := by linarith
  -- 1. Exact absolutely convergent value series
  have hseries : Summable (fun p : ℕ => |v (p + 2) - v (p + 1)|) ∧
      v 1 + ∑' p : ℕ, (v (p + 2) - v (p + 1)) = JStar k σ :=
    ⟨valueSeries_summable_abs hv, valueSeries_tsum_eq hv⟩
  -- 2. Global optimality of (f_min cStar, g_c cStar)
  have hopt : IsOptimal k σ (f_min k B H cStar) (g_c B H cStar) := by
    refine ⟨admissible_f_min_g_c hk hB0 H σ hcStar_mem, ?_⟩
    rw [witsCost_f_min_g_c hk hB0 H σ hcStar_mem,
        M_val_min_eq_JStar hk (le_of_lt hσ) hB hH hcStar_mem hcStar_min]
  -- 3. A.e. convergence of f_n(σU) → f_min(σU) outside the countable tie set
  have hfn_ae : ∀ᵐ u ∂stdGauss,
      Tendsto (fun n => f_n n (σ * u)) atTop (𝓝 (f_min k B H cStar (σ * u))) := by
    filter_upwards [ae_unique_minimizer hk hB0 H (ne_of_gt hσ) hcStar_mem] with u huniq
    exact tendsto_approx_minimizer_of_unique hk hB0 H (σ * u) hcn_mem hcStar_mem hcn_tendsto
      hε_nonneg hε_tendsto (hfn_approx (σ * u)) huniq
  -- 4. L² convergence of both realized controls
  have hL2_first := tendsto_firstAction_L2 hk hB0 H σ C hC hcStar_mem hfn_meas hfn_env hfn_ae
  have hL2_second_raw := tendsto_secondAction_L2 hk hB0 H σ C hC hcn_mem hcStar_mem hcn_tendsto
    hfn_meas hfn_env hfn_ae
  have hL2_second : Tendsto (fun n =>
      ∫ p : ℝ × ℝ,
        ((-g_c B H (c_n n) (f_n n (σ * p.1) + p.2)) -
          (-g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2))) ^ 2 ∂stdGaussProd)
      atTop (𝓝 0) := by
    refine hL2_second_raw.congr fun n => ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    ring
  exact ⟨hseries, hopt, hL2_first, hL2_second⟩

/-- **Theorem 2.1 end-to-end corollary wired directly to `exists_minimizing_code` and
`table_selection_valueSeries_tsum_eq`**: given any sequence of finite rational table covers of
`CodeCube` satisfying the Section 2.4 accuracy hypotheses, the table-selected scores `v_p`
satisfy the exact absolutely convergent value series for `JStar k σ`, and any coordinatewise
convergent selection `(c_n, f_n)` approaching a minimizer `c*` achieves global optimality and
coupled `L²` convergence of both controls. -/
theorem theorem_2_1_from_tables {k σ B H C : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    (hB : 2 + 2 * σ ≤ B) (hH : 2 + 2 * σ + 2 * σ ^ 2 ≤ H) (hC : 0 ≤ C)
    {Rect : ℕ → Type*}
    (rects : ∀ p, Finset (Rect p)) (hrects : ∀ p, (rects p).Nonempty)
    (s : ∀ p, Rect p → ℝ) (J_rep : ∀ p, Rect p → ℝ)
    (mem : ∀ p, ↥CodeCube → Rect p → Prop)
    (hcover : ∀ p, 1 ≤ p → ∀ c : ↥CodeCube, ∃ r ∈ rects p, mem p c r)
    (hrect_ne : ∀ p, 1 ≤ p → ∀ r ∈ rects p, ∃ c : ↥CodeCube, mem p c r)
    (hs_err : ∀ p, 1 ≤ p → ∀ c r, r ∈ rects p → mem p c r →
      |s p r - M_val k σ B H c.1| ≤ 4 * stageEta p)
    (hrep_err : ∀ p, 1 ≤ p → ∀ r ∈ rects p, J_rep p r ≤ s p r + 3 * stageEta p)
    {c_n : ℕ → (ℕ → ℝ)} {cStar : ℕ → ℝ}
    (hcn_mem : ∀ n, c_n n ∈ CodeCube) (hcStar_mem : cStar ∈ CodeCube)
    (hcStar_min : IsMinOn (M_val k σ B H) CodeCube cStar)
    (hcn_tendsto : Tendsto c_n atTop (𝓝 cStar))
    {f_n : ℕ → (ℝ → ℝ)} {ε : ℕ → ℝ}
    (hfn_meas : ∀ n, Measurable (f_n n))
    (hfn_env : ∀ n x, |f_n n x| ≤ 2 * |x| + C)
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hfn_approx : ∀ x : ℝ, ∀ᶠ n in atTop,
      Q_c k B H (c_n n) x (f_n n x) ≤ m_c k B H (c_n n) x + ε n) :
    let v : ℕ → ℝ := fun p => minTableScore (rects p) (hrects p) (s p)
    (Summable (fun p : ℕ => |v (p + 2) - v (p + 1)|) ∧
      v 1 + ∑' p : ℕ, (v (p + 2) - v (p + 1)) = JStar k σ) ∧
    IsOptimal k σ (f_min k B H cStar) (g_c B H cStar) ∧
    (Tendsto (fun n =>
        ∫ u : ℝ, ((f_n n (σ * u) - σ * u) - (f_min k B H cStar (σ * u) - σ * u)) ^ 2 ∂stdGauss)
        atTop (𝓝 0) ∧
     Tendsto (fun n =>
        ∫ p : ℝ × ℝ,
          ((-g_c B H (c_n n) (f_n n (σ * p.1) + p.2)) -
            (-g_c B H cStar (f_min k B H cStar (σ * p.1) + p.2))) ^ 2 ∂stdGaussProd)
        atTop (𝓝 0)) := by
  intro v
  have hB0 : 0 ≤ B := by linarith
  have hinf : ∀ c : ↥CodeCube, JStar k σ ≤ M_val k σ B H c.1 := fun c =>
    JStar_le_M_val hk hB0 H σ c.2
  have hatt : ∃ c0 : ↥CodeCube, M_val k σ B H c0.1 = JStar k σ := by
    obtain ⟨c0, hc0, hmin0⟩ := exists_minimizing_code hk hB0 σ H
    exact ⟨⟨c0, hc0⟩, M_val_min_eq_JStar hk (le_of_lt hσ) hB hH hc0 hmin0⟩
  have hseries := table_selection_valueSeries_tsum_eq rects hrects s J_rep
    (fun c : ↥CodeCube => M_val k σ B H c.1) (JStar k σ) mem
    hinf hatt hcover hrect_ne hs_err hrep_err
  have hv : ∀ p, 1 ≤ p → |v p - JStar k σ| ≤ (2 : ℝ) ^ (-(p : ℤ)) := fun p hp =>
    (table_selection_theorem (rects p) (hrects p) (s p) (J_rep p)
      (fun c : ↥CodeCube => M_val k σ B H c.1) (JStar k σ) (mem p) p
      hinf hatt (hcover p hp) (hrect_ne p hp) (hs_err p hp) (hrep_err p hp)).1.2
  have hmaster := theorem_2_1_master hk hσ hB hH hC hcn_mem hcStar_mem hcStar_min hcn_tendsto hv
    hfn_meas hfn_env hε_nonneg hε_tendsto hfn_approx
  exact ⟨hseries, hmaster.2.1, hmaster.2.2⟩

end Witsenhausen
