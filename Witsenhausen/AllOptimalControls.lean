module

public import Witsenhausen.PosteriorRepresentation
public import Witsenhausen.PolicyUniqueness

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
namespace Witsenhausen

theorem observation_ae_iff {f g h : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (σ : ℝ) :
    (∀ᵐ p ∂stdGaussProd, g (f (σ * p.1) + p.2) = h (f (σ * p.1) + p.2)) ↔
    g =ᵐ[volume] h := by
  have shift (x : ℝ) : (∀ᵐ v ∂stdGauss, g (x + v) = h (x + v)) ↔ g =ᵐ[volume] h := by
    have e := ae_map_iff (μ := stdGauss) (f := fun v : ℝ => x + v)
      (p := fun y => g y = h y) (by fun_prop) (measurableSet_eq_fun hg hh)
    rw [← e, stdGauss, gaussianReal_map_const_add]
    change _ ↔ ∀ᵐ y ∂volume, g y = h y
    simp only [ae_iff]
    exact ⟨fun hv => (gaussianReal_absolutelyContinuous' _ one_ne_zero) hv,
      fun hv => (gaussianReal_absolutelyContinuous _ one_ne_zero) hv⟩
  unfold stdGaussProd
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  constructor
  · intro he
    obtain ⟨u,hu⟩ := he.exists
    exact (shift (f (σ*u))).mp hu
  · intro he
    exact Eventually.of_forall fun u => (shift (f (σ*u))).mpr he

theorem all_optimal_pairs {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {f g : ℝ → ℝ} (ha : Admissible σ f g) :
    witsCost k σ f g = JStar k σ ↔
    ∃ s : ℕ → Bool, (∀ p, stageTest k σ p s) ∧
      (∀ᵐ u ∂stdGauss, f (σ*u) = f_min k (BParam σ) (HParam σ) (stringToCode s) (σ*u)) ∧
      g =ᵐ[volume] g_c (BParam σ) (HParam σ) (stringToCode s) := by
  constructor
  · intro ho
    obtain ⟨hm,hp,hpc,hf⟩ := optimal_posterior_representation hk hs
      (BParam_ge σ) (HParam_ge σ) ha ho
    obtain ⟨s,he⟩ := exists_stringToCode _ (postCode_mem_codeCube ha.1)
    refine ⟨s, (stageTest_optimal_iff hk hs s).mp ?_, ?_, ?_⟩
    · rwa [he]
    · rwa [he]
    · rw [he]
      exact (observation_ae_iff ha.1 ha.2.1 hp.2.1 σ).mp
        (optimal_decoder_ae_eq hk ha hp ho hpc)
  · rintro ⟨s,hpass,hf,hg⟩
    have hc := stringToCode_mem_codeCube s
    have ha' := admissible_f_min_g_c hk (BParam_nonneg σ) (HParam σ) σ hc
    have hd := (observation_ae_iff ha.1 ha.2.1 ha'.2.1 σ).mpr hg
    rw [← (stageTest_optimal_iff hk hs s).mpr hpass,
      ← witsCost_f_min_g_c hk (BParam_nonneg σ) (HParam σ) σ hc]
    apply integral_congr_ae
    have hfst : ∀ᵐ p ∂stdGaussProd, f (σ*p.1) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) (σ*p.1) :=
      Measure.quasiMeasurePreserving_fst.ae hf
    filter_upwards [hfst, hd] with p hp hd'
    unfold costIntegrand
    rw [hd',hp]

theorem all_optimal_controls {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (ha : controlAdmissible σ u₁ u₂) :
    controlCost k σ u₁ u₂ = controlMinCost k σ ↔
    ∃ s : ℕ → Bool, (∀ p, stageTest k σ p s) ∧
      (∀ᵐ u ∂stdGauss, σ*u + u₁ (σ*u) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) (σ*u)) ∧
      (∀ᵐ y ∂volume, -u₂ y = g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  rw [controlCost_eq_witsCost, controlMinCost_eq_JStar]
  exact all_optimal_pairs hk hs ((controlAdmissible_iff σ u₁ u₂).mp ha)
end Witsenhausen
