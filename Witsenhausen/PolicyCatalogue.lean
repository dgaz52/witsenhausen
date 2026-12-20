module

public import Witsenhausen.PolicyRecovery

@[expose] public section

/-!
# Joint recovery of the set of optimal second actions

A catalogue row uses one word for all observations. This preserves the
dependence between the answers even when optimal pairs are nonunique.
The coverage bound is explicit. Removal of spurious rows is asymptotic.
-/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open RationalTables

def OptimalPair (k σ : ℚ) (a b : ℝ → ℝ) : Prop :=
  controlAdmissible σ a b ∧ controlCost k σ a b = controlMinCost k σ ∧ Continuous b

def catalogue {d : ℕ} (k σ : ℚ) (y : Fin d → ℚ) (p : ℕ) : List (Fin d → ℚ) :=
  let L := decoderWordLength k σ p
  ((List.range (2^L)).filter fun n =>
    decide (∀ i : Fin (p+1), passes (adaptiveStage k σ) i (natToBits L n) = true)).map
    fun n i => (decoderBox k σ (y i) p (natToBits L n)).1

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


theorem mem_catalogue {d : ℕ} (k σ : ℚ) (y : Fin d → ℚ) (p : ℕ) (q : Fin d → ℚ) :
    q ∈ catalogue k σ y p ↔ ∃ s, (∀ i ≤ p, passes (adaptiveStage k σ) i s = true) ∧
      (fun i => (decoderBox k σ (y i) p s).1) = q := by
  simp only [catalogue, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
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
    · funext i
      dsimp only [decoderBox,L]
      rw [decode_prefix_rect k σ p p le_rfl s]

private theorem passing_optimal {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (s : ℕ → Bool) (h : ∀ p, passes (adaptiveStage k σ) p s = true) :
    ∃ a : ℝ → ℝ, let b := fun y => -g_c (BParam σ) (HParam σ) (stringToCode s) y
                 controlAdmissible σ a b ∧ controlCost k σ a b = controlMinCost k σ := by
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  let g := g_c (BParam σ) (HParam σ) (stringToCode s)
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have had := admissible_f_min_g_c hk' (BParam_nonneg σ) (HParam σ) σ
    (stringToCode_mem_codeCube s)
  have ha : controlAdmissible σ (fun x => f x - x) (fun y => -g y) := by
    rw [controlAdmissible_iff]
    simp only [show ∀ x, x + (f x - x) = f x from fun x => by ring, neg_neg]
    exact had
  refine ⟨fun x => f x - x, ha, (all_solutions k σ hk hs ha).mpr ⟨s,h,?_,?_⟩⟩
  · exact Eventually.of_forall fun u => by dsimp [f]; ring
  · exact Eventually.of_forall fun y => neg_neg _

private theorem stage_radius_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    @FiniteRule.stageR (chosenFamily k σ hk hs) k σ p = (params k σ p).R := by
  unfold FiniteRule.stageR chosenFamily
  rw [FiniteRule.specialize_pick]
  rfl

private theorem stage_decoder_error {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (p : ℕ) (s : ℕ → Bool) (y : ℚ) (hy : |y| ≤ (params k σ p).R) :
    let a := adaptiveStage k σ p
    |g_c (BParam σ) (HParam σ) (stringToCode s) y -
      g_c (BParam σ) (HParam σ) (stageRepCode a.m a.l s) y| < stageEta p := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  have hY : |(y:ℝ)| ≤ (FiniteRule.stageS k σ p : ℝ) := by
    unfold FiniteRule.stageS
    rw [stage_radius_eq k σ hk hs p]
    have hy' : |(y:ℝ)| ≤ ((params k σ p).R : ℝ) := by exact_mod_cast hy
    exact hy'.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have h := FiniteRule.abs_g_c_sub_lt_of_inRect (k:ℝ) σ p
    (stringToCode_mem_codeCube s) (FiniteRule.inRect_stringToRect k σ p s) hY
  dsimp only at h
  rw [FiniteRule.repCode_stringToRect_eq] at h
  rw [← tables_eq k σ hk hs]
  refine h.trans_le (div_le_self (stageEta_pos p).le ?_)
  have hw : (1:ℝ) ≤ FiniteRule.stageW k σ p := by
    exact_mod_cast (FiniteRule.stageW_pos k σ p)
  linarith


/-- Uniform finite-stage coverage, with the same word across all observations. -/
theorem catalogue_covers {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {d : ℕ} (y : Fin d → ℚ) (p : ℕ) (hy : ∀ i, |y i| ≤ (params k σ p).R)
    (a b : ℝ → ℝ) (h : OptimalPair k σ a b) :
    ∃ q ∈ catalogue k σ y p, ∀ i, |(q i : ℝ) - b (y i)| < stageEta p + (1/2:ℝ)^p := by
  obtain ⟨s,hv,_,hb⟩ := (all_solutions k σ hk hs h.1).mp h.2.1
  have eq : b = fun z => -g_c (BParam σ) (HParam σ) (stringToCode s) z := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ h.2.2 (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg
    filter_upwards [hb] with z hz
    simpa only [neg_neg] using congrArg Neg.neg hz
  refine ⟨_, (mem_catalogue k σ y p _).mpr ⟨s,fun i _ => hv i,rfl⟩,?_⟩
  intro i
  rw [eq,one_div,inv_pow,← one_div]
  have hh := decoderBox_spec k σ (y i) p s
  have hw := (Rat.cast_lt (K := ℝ)).mpr hh.2.2
  push_cast at hw
  have he := abs_lt.mp (stage_decoder_error hk hs p s (y i) (hy i))
  exact abs_lt.mpr ⟨by linarith only [hh.2.1, hw, he.1], by linarith only [hh.1,he.2,show 0 < 1 / (2:ℝ)^p by positivity]⟩


/-- Every sufficiently late row is simultaneously close to the values of
one continuous optimal decoder. No uniqueness assumption is required. -/
theorem catalogue_sound_limit {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {d : ℕ} (y : Fin d → ℚ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in atTop, ∀ q ∈ catalogue k σ y p, ∃ a b : ℝ → ℝ, OptimalPair k σ a b ∧
        ∀ i, |(q i : ℝ) - b (y i)| < ε := by
  by_contra hn
  have hbad := frequently_atTop.mp (not_eventually.mp hn)
  push Not at hbad
  choose p hp q hq hfail using hbad
  choose s hv heq using fun n => (mem_catalogue k σ y (p n) (q n)).mp (hq n)
  have htop : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := s) (fun _ => Set.mem_univ _)
  have hf := htop.comp hφ.tendsto_atTop
  have hpass := survivor_limit hk hs hf ht (fun n => hv (φ n))
  obtain ⟨a,had,ho⟩ := passing_optimal hk hs t hpass
  let b := fun z => -g_c (BParam σ) (HParam σ) (stringToCode t) z
  have hab : OptimalPair k σ a b :=
    ⟨had,ho,(continuous_g_c_in_y _ _ (stringToCode_mem_codeCube t)).neg⟩
  have hclose : ∀ᶠ n in atTop, ∀ i, |(q (φ n) i : ℝ) - b (y i)| < ε := by
    apply eventually_all.mpr
    intro i
    have hl := (decoderBox_limit hk hs (y i) hf ht).1
    filter_upwards [Metric.tendsto_nhds.mp hl ε he] with n hn
    rw [← heq (φ n)]
    rw [Real.dist_eq] at hn
    exact hn
  obtain ⟨n,hn⟩ := hclose.exists
  obtain ⟨i,hi⟩ := hfail (φ n) a b hab
  exact (hn i).not_ge hi

theorem catalogue_converges {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {d : ℕ} (y : Fin d → ℚ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in atTop,
      (∀ a b : ℝ → ℝ, OptimalPair k σ a b →
        ∃ q ∈ catalogue k σ y p, ∀ i, |(q i : ℝ) - b (y i)| < ε) ∧
      (∀ q ∈ catalogue k σ y p, ∃ a b : ℝ → ℝ, OptimalPair k σ a b ∧
        ∀ i, |(q i : ℝ) - b (y i)| < ε) := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  have hR := FiniteRule.tendsto_stageR_atTop ((Rat.cast_pos (K := ℝ)).mpr hk)
    ((Rat.cast_pos (K := ℝ)).mpr hs)
  have hy : ∀ᶠ p in atTop, ∀ i, |y i| ≤ (params k σ p).R := by
    apply eventually_all.mpr
    intro i
    filter_upwards [tendsto_atTop.mp hR ⌈|y i|⌉₊] with p hp
    rw [stage_radius_eq k σ hk hs p] at hp
    exact (Nat.le_ceil |y i|).trans (Nat.cast_le.mpr hp)
  have hz := tendsto_stageEta_zero.add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  rw [add_zero] at hz
  filter_upwards [hy, hz.eventually (gt_mem_nhds he), catalogue_sound_limit hk hs y he]
    with p hp hε hsnd
  refine ⟨?_, hsnd⟩
  intro a b hab
  obtain ⟨q,hq,h⟩ := catalogue_covers hk hs y p hp a b hab
  exact ⟨q,hq,fun i => (h i).trans hε⟩


/-- The catalogue is nonempty even before the observation radius reaches
all the requested points. -/
theorem catalogue_nonempty {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {d : ℕ} (y : Fin d → ℚ) (p : ℕ) : ∃ q, q ∈ catalogue k σ y p := by
  obtain ⟨a,b,ha,ho,_⟩ := (solve_correct k σ hk hs).2.2.2.2.1
  obtain ⟨s,hv,_⟩ := (all_solutions k σ hk hs ha).mp ho
  exact ⟨_, (mem_catalogue k σ y p _).mpr ⟨s,fun i _ => hv i,rfl⟩⟩

/-- An intrinsic characterization of continuous optimal second actions by
rational samples. Rows chosen at different precisions need not be compatible.
Compactness recovers a single optimal pair realizing all the samples. -/
theorem optimal_decoder_iff_rows {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (y : ℕ → ℚ) (hy : Function.Surjective y) {b : ℝ → ℝ} (hb : Continuous b) :
    (∃ a, OptimalPair k σ a b) ↔
      ∀ n : ℕ, ∃ p ≥ n, ∃ q ∈ catalogue k σ (fun i : Fin (n+1) => y i) p,
        ∀ i : Fin (n+1), |(q i : ℝ) - b (y i)| < (1/2:ℝ)^n := by
  constructor
  · rintro ⟨a,h⟩ n
    obtain ⟨p,hp,hcov,_⟩ := ((eventually_ge_atTop n).and
      (catalogue_converges hk hs (fun i : Fin (n+1) => y i)
        (show 0 < (1/2:ℝ)^n by positivity))).exists
    exact ⟨p,hp,hcov a b h⟩
  intro h
  choose p hp q hq hclose using h
  choose s hv heq using fun n => (mem_catalogue k σ (fun i : Fin (n+1) => y i)
    (p n) (q n)).mp (hq n)
  have htop : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := s) (fun _ => Set.mem_univ _)
  have hf := htop.comp hφ.tendsto_atTop
  have hpass := survivor_limit hk hs hf ht (fun n => hv (φ n))
  obtain ⟨a,had,ho⟩ := passing_optimal hk hs t hpass
  let g := fun z => -g_c (BParam σ) (HParam σ) (stringToCode t) z
  have hg : Continuous g := (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube t)).neg
  have eq : g = b := by
    apply Rat.denseRange_cast.equalizer hg hb
    funext r
    obtain ⟨m,rfl⟩ := hy r
    apply tendsto_nhds_unique (decoderBox_limit hk hs (y m) hf ht).1
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).comp hφ.tendsto_atTop
    filter_upwards [hz.eventually (gt_mem_nhds he), tendsto_atTop.mp hφ.tendsto_atTop m]
      with n hε hn
    let i : Fin (φ n + 1) := ⟨m,Nat.lt_succ_of_le hn⟩
    have hrow := hclose (φ n) i
    rw [← heq (φ n)] at hrow
    rw [Real.dist_eq]
    exact hrow.trans hε
  rw [← eq]
  exact ⟨a,had,ho,hg⟩

end Witsenhausen.Numeric
