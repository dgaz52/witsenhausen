module

public import Witsenhausen.PolicyCatalogue

@[expose] public section

/-!
# Finite lists tracking both optimal controls

Each survivor supplies one complete policy description. Every optimal
pair has a path through these lists with convergence in both closed-loop
mean squares, up to the natural null sets of the two actions.
-/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open RationalTables

def packPolicy (z : Stage) (B H R T : ℕ) (s : ℕ → Bool) : Answer :=
  let r := z.rect s
  ⟨value z.data, B, H, R, z.m, z.l, r, List.ofFn fun i => mid T (policy z.data r i)⟩

def pathPolicy (k σ : ℚ) (p : ℕ) (s : ℕ → Bool) : Answer :=
  let t := params k σ p
  packPolicy (adaptiveStage k σ p) t.B t.H t.R t.T s

def policyList (k σ : ℚ) (p : ℕ) : List Answer :=
  let L := decoderWordLength k σ p
  ((List.range (2^L)).filter fun n =>
    decide (∀ i : Fin (p+1), passes (adaptiveStage k σ) i (natToBits L n) = true)).map
    fun n => pathPolicy k σ p (natToBits L n)

private theorem decode_prefix_rect (k σ : ℚ) (p i : ℕ) (hi : i ≤ p) (s : ℕ → Bool) :
    let L := decoderWordLength k σ p
    let a := adaptiveStage k σ i
    a.rect (natToBits L (prefixVal L s)) = a.rect s := by
  let a := adaptiveStage k σ i
  funext j
  apply Fin.ext
  dsimp only [Stage.rect]
  rw [prefixVal_eq_iff]
  intro r hr
  apply natToBits_prefixVal_eq
  have h₁ := Finset.le_sup (f := fun t => Nat.pair j.val t) (Finset.mem_range.mpr hr)
  have h₂ := Finset.le_sup (f := fun u => (Finset.range a.l).sup (fun t => Nat.pair u t))
    (Finset.mem_range.mpr j.isLt)
  unfold decoderWordLength
  refine lt_of_lt_of_le ?_ (le_maxH _ hi)
  exact Nat.lt_succ_of_le (h₁.trans h₂)


theorem mem_policyList (k σ : ℚ) (p : ℕ) (q : Answer) :
    q ∈ policyList k σ p ↔ ∃ s, (∀ i ≤ p, passes (adaptiveStage k σ) i s = true) ∧
      pathPolicy k σ p s = q := by
  simp only [policyList, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨n,⟨_,hn⟩,eq⟩
    exact ⟨_, fun i hi => hn ⟨i, Nat.lt_succ_of_le hi⟩,eq⟩
  · rintro ⟨s,hs,rfl⟩
    let L := decoderWordLength k σ p
    refine ⟨prefixVal L s, ⟨prefixVal_lt L s,?_⟩,?_⟩
    · intro i
      have hi := Nat.le_of_lt_succ i.isLt
      unfold passes
      rw [decode_prefix_rect k σ p i hi s]
      exact hs i hi
    · dsimp only [pathPolicy,packPolicy,L]
      rw [decode_prefix_rect k σ p p le_rfl s]


def Tracks (σ : ℝ) (A : ℕ → Answer) (f g : ℝ → ℝ) : Prop :=
  ({x | ¬ Tendsto (fun p => (A p).first σ x) atTop (𝓝 (f x))} : Set ℝ).Countable ∧
  TendstoLocallyUniformly (fun p => (A p).second) g atTop ∧
  Tendsto (fun p => ∫ u, ((A p).first σ (σ*u) - f (σ*u))^2 ∂stdGauss) atTop (𝓝 0) ∧
  Tendsto (fun p => ∫ q : ℝ × ℝ,
    ((A p).second (σ*q.1 + (A p).first σ (σ*q.1) + q.2) -
      g (σ*q.1 + f (σ*q.1) + q.2))^2 ∂stdGaussProd) atTop (𝓝 0)

end Witsenhausen.Numeric

namespace Witsenhausen.FiniteRule
open Numeric
set_option linter.concreteInstances false
variable [Family]

noncomputable def pathRow (k σ : ℝ) (s : ℕ → Bool) (p : ℕ) :=
  packPolicy (tables k σ p) (BParam σ) (HParam σ) (stageR k σ p) (stageT k σ p) s

noncomputable def pathFirst (k σ : ℝ) (s : ℕ → Bool) (p : ℕ) (x : ℝ) :=
  rowPolicy k σ p (stringToRect k σ p s) x - x

noncomputable def pathSecond (k σ : ℝ) (s : ℕ → Bool) (p : ℕ) (y : ℝ) :=
  -g_c (BParam σ) (HParam σ)
    (repCode (stageM k σ p) (stageL k σ p) (stringToRect k σ p s)) y

theorem pathFirst_eq (k σ : ℝ) (s : ℕ → Bool) (p : ℕ) :
    (pathRow k σ s p).first σ = pathFirst k σ s p := by
  funext x
  unfold pathRow packPolicy
  simp only [Numeric.Answer.first, List.length_ofFn, pathFirst, rowPolicy]
  split
  · have ht := gridNu_pos k σ p
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; change min _ (gridNu k σ p - 1) < gridNu k σ p; omega),
      List.getElem_ofFn, Option.getD_some]
    have mid_cast (L : ℕ) {n : ℕ} (i : Fin n) :
        (Numeric.mid L i : ℝ) = cellMid L n i := by simp [Numeric.mid,cellMid]
    rw [mid_cast]
    rfl
  · rfl

theorem path_bound {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) {p : ℕ} (hp : 1 ≤ p)
    {s : ℕ → Bool} (hpass : stageTest k σ p s) :
    controlAdmissible σ (pathFirst k σ s p) (pathSecond k σ s p) ∧
    controlCost k σ (pathFirst k σ s p) (pathSecond k σ s p) ≤
      JStar k σ + (2 : ℝ) ^ (-(p : ℤ)) := by
  have hp0 : p ≠ 0 := by omega
  unfold stageTest at hpass
  simp only [hp0, ↓reduceIte] at hpass
  have hrow := witsCost_rowPolicy_le hk hσ p (stringToRect k σ p s)
  have hcost_le := ((stage_table_selection hk hσ hp).2.2.2 (stringToRect k σ p s) hpass).2
  have hf_eq : (fun x => x + pathFirst k σ s p x) = rowPolicy k σ p (stringToRect k σ p s) := by
    ext x; unfold pathFirst; ring
  have hg_eq : (fun y => -pathSecond k σ s p y) =
      g_c (BParam σ : ℝ) (HParam σ : ℝ)
        (repCode (stageM k σ p) (stageL k σ p) (stringToRect k σ p s)) := by
    ext y; unfold pathSecond; ring
  refine ⟨?_, ?_⟩
  · rw [controlAdmissible_iff, hf_eq, hg_eq]
    exact hrow.1
  · rw [controlCost_eq_witsCost, hf_eq, hg_eq]
    exact hcost_le

theorem path_tracks {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    (s : ℕ → Bool) (hpass_all : ∀ p, stageTest k σ p s) :
    Tracks σ (pathRow k σ s)
      (fun x => f_min k (BParam σ) (HParam σ) (stringToCode s) x - x)
      (fun y => -g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  unfold Tracks
  simp only [pathFirst_eq]
  have hB0 : 0 ≤ (BParam σ : ℝ) := BParam_nonneg σ
  have hstab : ∀ h : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ i < h, (fun _ : ℕ => s) p i = s i :=
    fun _ => ⟨0,fun _ _ _ _ => rfl⟩
  let cStar : ℕ → ℝ := stringToCode s
  have hcStar_mem : cStar ∈ CodeCube := stringToCode_mem_codeCube s
  have hcStar_val : M_val k σ (BParam σ : ℝ) (HParam σ : ℝ) cStar = JStar k σ :=
    (stageTest_optimal_iff hk hσ s).mpr hpass_all
  have hcStar_min : IsMinOn (M_val k σ (BParam σ : ℝ) (HParam σ : ℝ)) CodeCube cStar := by
    intro c hc
    rw [hcStar_val]
    exact JStar_le_M_val hk hB0 (HParam σ : ℝ) σ hc
  let c_rep : ℕ → (ℕ → ℝ) := fun p => repCode (stageM k σ p) (stageL k σ p) (stringToRect k σ p s)
  have hc_rep_mem : ∀ p, c_rep p ∈ CodeCube := fun p => repCode_mem_codeCube _ _ _
  have hc_rep_eq : ∀ p, c_rep p = stageRepCode (stageM k σ p) (stageL k σ p) (s) :=
    fun p => repCode_stringToRect_eq k σ p (s)
  have hc_rep_tendsto : Tendsto c_rep atTop (𝓝 cStar) := by
    have h := tendsto_stageRepCode_of_prefix_stabilizes hstab
      (tendsto_stageM_atTop hk hσ) (tendsto_stageL_atTop hk hσ)
    exact h.congr (fun p => (hc_rep_eq p).symm)
  let fStar : ℝ → ℝ := f_min k (BParam σ : ℝ) (HParam σ : ℝ) cStar
  let gStar : ℝ → ℝ := g_c (BParam σ : ℝ) (HParam σ : ℝ) cStar
  let u₁Star : ℝ → ℝ := fun x => fStar x - x
  let u₂Star : ℝ → ℝ := fun y => -gStar y
  let f_n : ℕ → (ℝ → ℝ) := fun p => rowPolicy k σ p (stringToRect k σ p s)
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
    exact rowPolicy_condLoss_le hk hσ p (stringToRect k σ p s) hx_le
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
    (fun p x => abs_rowPolicy_le hk hσ (Nat.succ_pos p) (stringToRect k σ (p + 1) s) x)
    (fun p => hε_nonneg (p + 1))
    ((tendsto_add_atTop_iff_nat 1).mpr hε_tendsto)
    (fun x => (Filter.tendsto_add_atTop_nat 1).eventually (hfn_approx x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : { x : ℝ | ¬ Filter.Tendsto (fun p => pathFirst k σ s p x) Filter.atTop (nhds (u₁Star x)) } ⊆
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
      have htend_u₁ : Tendsto (fun p => pathFirst k σ s p x) atTop (𝓝 (u₁Star x)) :=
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
    have h1 : σ * q.1 + pathFirst k σ s (p + 1) (σ * q.1) + q.2 = f_n (p + 1) (σ * q.1) + q.2 := by
      dsimp only [pathFirst, f_n]; ring
    have h2 : σ * q.1 + u₁Star (σ * q.1) + q.2 = fStar (σ * q.1) + q.2 := by
      dsimp only [u₁Star]; ring
    rw [h1, h2]
    rfl


end Witsenhausen.FiniteRule

namespace Witsenhausen.Numeric
open FiniteRule

theorem path_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (s : ℕ → Bool) (p : ℕ) :
    pathPolicy k σ p s = @pathRow (chosenFamily k σ hk hs) k σ s p := by
  unfold pathRow
  rw [tables_eq, ← params_B k σ p, ← params_H k σ p]
  unfold FiniteRule.stageR FiniteRule.stageT chosenFamily
  rw [specialize_pick]
  rfl

/-- Every listed pair is admissible and near optimal, even when its word
does not extend to an infinite passing stream. The cost field estimates
the minimum independently of the selected word. -/
theorem policyList_sound {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} (hp : 1 ≤ p) {A : Answer} (hA : A ∈ policyList k σ p) :
    |(A.cost : ℝ) - controlMinCost k σ| ≤ (2:ℝ)^(-(p:ℤ)) ∧
    controlAdmissible σ (A.first σ) A.second ∧
    controlCost k σ (A.first σ) A.second ≤ controlMinCost k σ + (2:ℝ)^(-(p:ℤ)) := by
  obtain ⟨s,hv,rfl⟩ := (mem_policyList k σ p A).mp hA
  refine ⟨(solve_correct k σ hk hs).1 p hp,?_⟩
  let _ : Family := chosenFamily k σ hk hs
  have h : FiniteRule.stageTest k σ p s := by
    rw [← tests, tables_eq k σ hk hs]
    exact hv p le_rfl
  rw [path_eq k σ hk hs, pathFirst_eq, controlMinCost_eq_JStar]
  exact path_bound (Rat.cast_pos.mpr hk) (Rat.cast_pos.mpr hs) hp h

theorem recover_continuous_pairs {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ A : ℕ → Answer, (∀ p, A p ∈ policyList k σ p) ∧
      ∃ f g : ℝ → ℝ, (∀ᵐ u ∂stdGauss, a ((σ:ℝ)*u) = f ((σ:ℝ)*u)) ∧
        b =ᵐ[volume] g ∧ Continuous g ∧ Tracks σ A f g := by
  obtain ⟨s,hv,hf,hg⟩ := (all_solutions k σ hk hs ha).mp ho
  let _ : Family := chosenFamily k σ hk hs
  have hp : ∀ p, FiniteRule.stageTest k σ p s := by
    intro p
    rw [← tests, tables_eq k σ hk hs]
    exact hv p
  refine ⟨fun p => pathPolicy k σ p s, fun p =>
    (mem_policyList k σ p _).mpr ⟨s, fun i _ => hv i,rfl⟩,
    fun x => f_min k (BParam σ) (HParam σ) (stringToCode s) x - x,
    fun y => -g_c (BParam σ) (HParam σ) (stringToCode s) y, ?_, ?_,
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg, ?_⟩
  · filter_upwards [hf] with u hu
    rw [← hu]
    ring
  · filter_upwards [hg] with z hz
    simpa only [neg_neg] using congrArg Neg.neg hz
  · simp only [path_eq k σ hk hs]
    exact path_tracks (Rat.cast_pos.mpr hk) (Rat.cast_pos.mpr hs) s hp


theorem recover_all_pairs {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ A : ℕ → Answer, (∀ p, A p ∈ policyList k σ p) ∧
      ∃ f g : ℝ → ℝ, (∀ᵐ u ∂stdGauss, a ((σ:ℝ)*u) = f ((σ:ℝ)*u)) ∧
        b =ᵐ[volume] g ∧ Tracks σ A f g := by
  obtain ⟨A,hA,f,g,hf,hg,_,ht⟩ := recover_continuous_pairs hk hs ha ho
  exact ⟨A,hA,f,g,hf,hg,ht⟩

/-- Convergence holds for the original optimal actions evaluated at their
own random inputs, even if their pointwise versions are irregular. -/
theorem recover_in_mean_square {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ A : ℕ → Answer, (∀ p, A p ∈ policyList k σ p) ∧
      Tendsto (fun p => ∫ u, ((A p).first σ (σ*u) - a (σ*u))^2 ∂stdGauss) atTop (𝓝 0) ∧
      Tendsto (fun p => ∫ q : ℝ × ℝ,
        ((A p).second (σ*q.1 + (A p).first σ (σ*q.1) + q.2) -
          b (σ*q.1 + a (σ*q.1) + q.2))^2 ∂stdGaussProd) atTop (𝓝 0) := by
  obtain ⟨A,hA,f,g,hf,hg,hc,_,_,h₁,h₂⟩ := recover_continuous_pairs hk hs ha ho
  refine ⟨A,hA,h₁.congr (fun p => ?_),h₂.congr (fun p => ?_)⟩
  · apply integral_congr_ae
    filter_upwards [hf] with u hu
    rw [hu]
  · have hd := (observation_ae_iff (f := fun x => x + a x)
      (measurable_id.add ha.1) ha.2.1 hc.measurable σ).mpr hg
    have he : ∀ᵐ q ∂stdGaussProd, a (σ*q.1) = f (σ*q.1) :=
      Measure.quasiMeasurePreserving_fst.ae hf
    apply integral_congr_ae
    filter_upwards [he,hd] with q hq hobs
    rw [hobs,hq]

theorem policyList_nonempty {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    ∃ A, A ∈ policyList k σ p := by
  obtain ⟨a,b,ha,ho,_⟩ := (solve_correct k σ hk hs).2.2.2.2.1
  obtain ⟨A,hA,_⟩ := recover_all_pairs hk hs ha ho
  exact ⟨A p,hA p⟩

end Witsenhausen.Numeric
