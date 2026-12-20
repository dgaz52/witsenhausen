module
public import Witsenhausen.NamedTests
@[expose] public section

/-! Exact optimality from finite tests with varying rational parameters.
The two ceiling constants can change discontinuously. Only their finite
range is needed to obtain eventual exact optimality for a fixed path. -/
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

variable {k σ : ℝ} {f g : ℚ → ℚ}

theorem tol_limit : Tendsto (fun p => (tol p:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def,tol,one_div] using h

theorem posterior_path (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    {a b : ℝ → ℝ} (ha : Admissible σ a b) (ho : witsCost k σ a b = JStar k σ) :
    ∃ s, (∀ p, accepts f g p s = true) ∧
      ∀ p, let τ : ℝ := axis f g g p
           (∀ᵐ u ∂stdGauss, a (σ*u) = f_min k (BParam τ) (HParam τ) (stringToCode s) (σ*u)) ∧
           b =ᵐ[volume] g_c (BParam τ) (HParam τ) (stringToCode s) := by
  obtain ⟨s,he⟩ := exists_stringToCode _ (postCode_mem_codeCube ha.1)
  suffices ∀ p, accepts f g p s = true ∧
      (let τ : ℝ := axis f g g p
       (∀ᵐ u ∂stdGauss, a (σ*u) = f_min k (BParam τ) (HParam τ) (stringToCode s) (σ*u)) ∧
       b =ᵐ[volume] g_c (BParam τ) (HParam τ) (stringToCode s)) from
    ⟨s,fun p => (this p).1,fun p => (this p).2⟩
  intro p
  have w := window hk hs hf hg p
  let τ : ℝ := axis f g g p
  have hB : 2 + 2*σ ≤ (BParam τ:ℝ) := by linarith [BParam_ge τ,show σ ≤ τ from w.lower]
  have hH : 2 + 2*σ + 2*σ^2 ≤ (HParam τ:ℝ) := by
    nlinarith [HParam_ge τ,show σ ≤ τ from w.lower]
  obtain ⟨hm,hp,hpc,hae⟩ := optimal_posterior_representation hk hs hB hH ha ho
  constructor
  · apply (test_estimate w.posL w.posT p s).1
    have h := w.forward _ (stringToCode_mem_codeCube s) (by rw [he,controlMinCost_eq_JStar]; exact hm)
    linarith only [h,(abs_le.mp w.diff).1]
  · dsimp only
    rw [he]
    exact ⟨hae,(observation_ae_iff ha.1 ha.2.1 hp.2.1 σ).mp
      (optimal_decoder_ae_eq hk ha hp ho hpc)⟩

theorem axes_finite (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) (p : ℕ) :
    (BParam (axis f g g p),HParam (axis f g g p)) ∈
      (Set.Iic (BParam (σ+1))) ×ˢ (Set.Iic (HParam (σ+1))) := by
  have w := window hk hs hf hg p
  constructor
  · exact Nat.ceil_mono (by linarith [w.upper] : 2+2*(axis f g g p:ℝ) ≤ 2+2*(σ+1))
  · exact Nat.ceil_mono (by nlinarith [w.upper,w.lower] :
      2+2*(axis f g g p:ℝ)+2*(axis f g g p:ℝ)^2 ≤ 2+2*(σ+1)+2*(σ+1)^2)

theorem path_optimal (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    {s : ℕ → Bool} (h : ∀ p, accepts f g p s = true) :
    ∀ᶠ p in atTop, let τ : ℝ := axis f g g p
      M_val k σ (BParam τ) (HParam τ) (stringToCode s) = JStar k σ := by
  let loss := fun x : ℕ × ℕ => M_val k σ x.1 x.2 (stringToCode s) - controlMinCost k σ
  let A := (Set.Iic (BParam (σ+1))) ×ˢ (Set.Iic (HParam (σ+1)))
  have hlim : Tendsto (fun p => 8*(tol p:ℝ)) atTop (𝓝 0) := by
    simpa using tol_limit.const_mul 8
  have hp : ∀ᶠ p in atTop, ∀ x ∈ A, loss x ≤ 8*(tol p:ℝ) → loss x ≤ 0 := by
    apply (eventually_all_finite ((Set.finite_Iic _).prod (Set.finite_Iic _))).mpr
    intro x _
    by_cases hx : loss x ≤ 0
    · exact Eventually.of_forall fun _ _ => hx
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_of_not_ge hx))] with p hp
    exact fun he => (not_lt_of_ge he hp).elim
  filter_upwards [hp,hlim.eventually (gt_mem_nhds hk)] with p he hsmall
  have w := window hk hs hf hg p
  have ht := (test_estimate w.posL w.posT p s).2 (h p)
  have ht0 : 0 < (tol p:ℝ) := by unfold tol; positivity
  have hb := w.backward _ (stringToCode_mem_codeCube s) (by linarith [w.bound])
  apply le_antisymm _ (JStar_le_M_val hk (BParam_nonneg _) _ _ (stringToCode_mem_codeCube s))
  have h1 := he _ (axes_finite hk hs hf hg p)
  dsimp only [loss] at h1
  rw [← controlMinCost_eq_JStar]
  exact sub_nonpos.mp (h1 (by linarith only [hb,ht,(abs_le.mp w.diff).2]))

theorem optimal_iff_path (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) :
    controlCost k σ a b = controlMinCost k σ ↔
    ∃ s, (∀ p, accepts f g p s = true) ∧
      ∀ p, let τ : ℝ := axis f g g p
           (∀ᵐ u ∂stdGauss, σ*u + a (σ*u) =
              f_min k (BParam τ) (HParam τ) (stringToCode s) (σ*u)) ∧
           (∀ᵐ y ∂volume, -b y = g_c (BParam τ) (HParam τ) (stringToCode s) y) := by
  rw [controlCost_eq_witsCost,controlMinCost_eq_JStar]
  have had := (controlAdmissible_iff σ a b).mp ha
  constructor
  · exact fun ho => posterior_path hk hs hf hg had ho
  rintro ⟨s,hpass,hψ⟩
  obtain ⟨p,hp⟩ := (path_optimal hk hs hf hg hpass).exists
  let τ : ℝ := axis f g g p
  have hc := stringToCode_mem_codeCube s
  have he := admissible_f_min_g_c hk (BParam_nonneg τ) (HParam τ) σ hc
  obtain ⟨h1,h2⟩ := hψ p
  have h3 := (observation_ae_iff had.1 had.2.1 he.2.1 σ).mpr h2
  dsimp only at hp
  rw [← hp,← witsCost_f_min_g_c hk (BParam_nonneg _) _ _ hc]
  apply integral_congr_ae
  have hfst : ∀ᵐ q ∂stdGaussProd, σ*q.1 + a (σ*q.1) =
      f_min k (BParam τ) (HParam τ) (stringToCode s) (σ*q.1) :=
    Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hfst,h3] with q hq hd
  unfold costIntegrand
  dsimp only at hd ⊢
  rw [hd,hq]

end Witsenhausen.Numeric.Named
