module
public import Witsenhausen.NamedWords
@[expose] public section

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

def Unique (k σ : ℝ) : Prop :=
  ∀ a b c d : ℝ → ℝ, controlAdmissible σ a b → controlAdmissible σ c d →
    controlCost k σ a b = controlMinCost k σ → controlCost k σ c d = controlMinCost k σ →
    (∀ᵐ u ∂stdGauss, a (σ*u) = c (σ*u)) ∧ b =ᵐ[volume] d

variable {k σ : ℝ} {f g : ℚ → ℚ}

noncomputable def shape (f g : ℚ → ℚ) (p : ℕ) := (BParam (axis f g g p),HParam (axis f g g p))

theorem recurring (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) :
    ∃ j, ∃ᶠ p in atTop, shape f g p = shape f g j := by
  let A := (Set.Iic (BParam (σ+1))) ×ˢ (Set.Iic (HParam (σ+1)))
  have he : ∃ x ∈ A, ∃ᶠ p in atTop, shape f g p = x := by
    by_contra! hn
    have ht : ∀ᶠ p in atTop, ∀ x ∈ A, shape f g p ≠ x := by
      apply (eventually_all_finite ((Set.finite_Iic _).prod (Set.finite_Iic _))).mpr
      intro x hx
      exact hn x hx
    obtain ⟨p,hp⟩ := ht.exists
    exact hp _ (axes_finite hk hs hf hg p) rfl
  obtain ⟨x,_,hx⟩ := he
  obtain ⟨j,hj⟩ := hx.exists
  exact ⟨j,hj.symm ▸ hx⟩

theorem recurring_optimal (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    {j : ℕ} (hj : ∃ᶠ p in atTop, shape f g p = shape f g j)
    {s : ℕ → Bool} (h : ∀ i, accepts f g i s = true) :
    let τ : ℝ := axis f g g j
    let b := fun y => -g_c (BParam τ) (HParam τ) (stringToCode s) y
    ∃ a, controlAdmissible σ a b ∧ controlCost k σ a b = controlMinCost k σ := by
  obtain ⟨p,hp,hopt⟩ := (hj.and_eventually (path_optimal hk hs hf hg h)).exists
  intro τ b
  have he : M_val k σ (BParam τ) (HParam τ) (stringToCode s) = JStar k σ := by
    change M_val k σ (shape f g j).1 (shape f g j).2 _ = _
    rw [← hp]
    exact hopt
  refine ⟨fun x => f_min k (BParam τ) (HParam τ) (stringToCode s) x - x,?_,?_⟩
  · rw [controlAdmissible_iff]
    simp only [b,add_sub_cancel,neg_neg]
    exact admissible_f_min_g_c hk (BParam_nonneg τ) _ _ (stringToCode_mem_codeCube s)
  · rw [controlCost_eq_witsCost,controlMinCost_eq_JStar]
    simp only [b,add_sub_cancel,neg_neg]
    exact (witsCost_f_min_g_c hk (BParam_nonneg τ) _ _ (stringToCode_mem_codeCube s)).trans he

def Spread (f g : ℚ → ℚ) (l τ y ε : ℚ) (p : ℕ) : Prop :=
  ∀ s ∈ words f g l τ p, ∀ t ∈ words f g l τ p,
    (decoderBox l τ y p s).2 - (decoderBox l τ y p t).1 < ε

theorem collapse (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) {j : ℕ} (hj : ∃ᶠ p in atTop, shape f g p = shape f g j)
    (y ε : ℚ) (he : 0 < ε) :
    ∀ᶠ p in atTop, Spread f g (axis f g f j) (axis f g g j) y ε p := by
  by_contra hn
  have hbad := frequently_atTop.mp (not_eventually.mp hn)
  unfold Spread at hbad
  push Not at hbad
  choose p hp s h₁ t h₂ hgap using hbad
  have htop : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  obtain ⟨⟨a,b⟩,_,φ,hφ,hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => (s n, t n)) (fun _ => Set.mem_univ _)
  have ha : Tendsto (s ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto (a,b)).comp hlim
  have hb : Tendsto (t ∘ φ) atTop (𝓝 b) := (continuous_snd.tendsto (a,b)).comp hlim
  have htop' := htop.comp hφ.tendsto_atTop
  have sa := survivor htop' ha (fun n => h₁ (φ n))
  have sb := survivor htop' hb (fun n => h₂ (φ n))
  obtain ⟨u,hu₁,hu₂⟩ := recurring_optimal hk hs hf hg hj sa
  obtain ⟨v,hv₁,hv₂⟩ := recurring_optimal hk hs hf hg hj sb
  have heq := Measure.eq_of_ae_eq (hu u _ v _ hu₁ hv₁ hu₂ hv₂).2
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube a)).neg
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube b)).neg
  have w := window hk hs hf hg j
  have hl := (decoderBox_limit w.posL w.posT y htop' ha).2.sub
    (decoderBox_limit w.posL w.posT y htop' hb).1
  have hle := ge_of_tendsto hl (b := (ε:ℝ)) (Eventually.of_forall fun n => by
    simpa only [Rat.cast_sub, Function.comp_apply] using
      (Rat.cast_le (K := ℝ)).mpr (hgap (φ n)))
  have ey := congrFun heq (y:ℝ)
  rw [ey, sub_self] at hle
  exact (not_le_of_gt ((Rat.cast_pos (K := ℝ)).mpr he)) hle

end Witsenhausen.Numeric.Named
