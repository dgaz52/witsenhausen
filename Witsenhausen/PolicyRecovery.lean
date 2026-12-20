module

public import Witsenhausen.DecoderEnumeration

@[expose] public section

/-!
# Compactness of cumulative survivors

The limiting object of any convergent sequence of surviving bit streams
passes every fixed test. Both endpoints of the computed decoder interval
converge to the second action of the limiting stream. Hence uniqueness
of the optimal pair forces all surviving intervals to concentrate.
-/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open RationalTables

private theorem stable_prefix {s : ℕ → ℕ → Bool} {t : ℕ → Bool}
    (h : Tendsto s atTop (𝓝 t)) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ i < m, s n i = t i := by
  apply (eventually_all_finite (Set.finite_Iio m)).mpr
  intro i _
  exact (tendsto_pi_nhds.mp h i).eventually (show ∀ᶠ x in 𝓝 (t i), x = t i by simp)

theorem survivor_limit {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ → ℕ} {s : ℕ → ℕ → Bool} {t : ℕ → Bool}
    (hp : Tendsto p atTop atTop) (ht : Tendsto s atTop (𝓝 t))
    (hv : ∀ n i, i ≤ p n → passes (adaptiveStage k σ) i (s n) = true) :
    ∀ i, passes (adaptiveStage k σ) i t = true := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  rw [← tables_eq k σ hk hs] at hv ⊢
  intro i
  obtain ⟨n,hn,he⟩ := ((tendsto_atTop.mp hp i).and
    (stable_prefix ht (FiniteRule.stageHorizon k σ i))).exists
  exact (FiniteRule.tests k σ i t).mpr
    ((FiniteRule.stageTest_depends_on_prefix k σ i (s n) t he).mp
      ((FiniteRule.tests k σ i (s n)).mp (hv n i hn)))

theorem decoderBox_limit {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) (y : ℚ)
    {p : ℕ → ℕ} {s : ℕ → ℕ → Bool} {t : ℕ → Bool}
    (hp : Tendsto p atTop atTop) (ht : Tendsto s atTop (𝓝 t)) :
    let u := -g_c (BParam σ) (HParam σ) (stringToCode t) y
    Tendsto (fun n => ((decoderBox k σ y (p n) (s n)).1 : ℝ)) atTop (𝓝 u) ∧
    Tendsto (fun n => ((decoderBox k σ y (p n) (s n)).2 : ℝ)) atTop (𝓝 u) := by
  intro u
  let a := adaptiveStage k σ
  let v := fun n => -g_c (BParam σ) (HParam σ)
    (stageRepCode (a (p n)).m (a (p n)).l (s n)) y
  have hlim : Tendsto v atTop (𝓝 u) := by
    let _ : FiniteRule.Family := chosenFamily k σ hk hs
    have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
    have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
    have hm : Tendsto (fun n => (a (p n)).m) atTop atTop := by
      unfold a
      rw [← tables_eq k σ hk hs]
      exact (FiniteRule.tendsto_stageM_atTop hk' hs').comp hp
    have hl : Tendsto (fun n => (a (p n)).l) atTop atTop := by
      unfold a
      rw [← tables_eq k σ hk hs]
      exact (FiniteRule.tendsto_stageL_atTop hk' hs').comp hp
    have hc := tendsto_stageRepCode_of_prefix_stabilizes
      (s_n := s) (sStar := t) (fun m => eventually_atTop.1 (stable_prefix ht m)) hm hl
    exact ((continuousOn_g_c_code (BParam σ) (HParam σ) y).continuousWithinAt
      (stringToCode_mem_codeCube t) |>.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall fun _ =>
        stageRepCode_mem_codeCube _ _ _⟩)).neg
  let z := fun n => decoderBox k σ y (p n) (s n)
  have hwidth (n : ℕ) : ((z n).2 : ℝ) - (z n).1 < (1/2:ℝ)^(p n) := by
    rw [one_div, inv_pow, ← one_div]
    have e := (Rat.cast_lt (K := ℝ)).mpr (decoderBox_spec k σ y (p n) (s n)).2.2
    push_cast at e
    exact e
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).comp hp
  have hle (n : ℕ) : ((z n).1 : ℝ) ≤ v n ∧ v n ≤ ((z n).2 : ℝ) :=
    ⟨(decoderBox_spec k σ y (p n) (s n)).1, (decoderBox_spec k σ y (p n) (s n)).2.1⟩
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hlim.sub hz)
      hlim ?_ (fun n => (hle n).1)
    intro n
    change v n - (1/2:ℝ)^(p n) ≤ ((z n).1 : ℝ)
    linarith [(hle n).2, hwidth n]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (by simpa only [add_zero] using hlim.add hz)
      (fun n => (hle n).2) ?_
    intro n
    change ((z n).2 : ℝ) ≤ v n + (1/2:ℝ)^(p n)
    linarith [(hle n).1, hwidth n]

/-- Essential uniqueness refers to the actual additive controls. -/
def UniqueControls (k σ : ℚ) : Prop :=
  ∀ a b c d : ℝ → ℝ, controlAdmissible σ a b → controlAdmissible σ c d →
    controlCost k σ a b = controlMinCost k σ → controlCost k σ c d = controlMinCost k σ →
    (∀ᵐ u ∂stdGauss, a ((σ:ℝ)*u) = c ((σ:ℝ)*u)) ∧ b =ᵐ[volume] d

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

theorem eventual_decoderSpread {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hu : UniqueControls k σ) (y ε : ℚ) (he : 0 < ε) :
    ∀ᶠ p in atTop, decoderSpread k σ y ε p := by
  by_contra hn
  have hbad := frequently_atTop.mp (not_eventually.mp hn)
  unfold decoderSpread at hbad
  push Not at hbad
  choose p hp s t h₁ h₂ hgap using hbad
  have htop : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  obtain ⟨⟨a,b⟩,_,φ,hφ,hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => (s n, t n)) (fun _ => Set.mem_univ _)
  have ha : Tendsto (s ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto (a,b)).comp hlim
  have hb : Tendsto (t ∘ φ) atTop (𝓝 b) := (continuous_snd.tendsto (a,b)).comp hlim
  have hf := htop.comp hφ.tendsto_atTop
  have sa := survivor_limit hk hs hf ha (fun n => h₁ (φ n))
  have sb := survivor_limit hk hs hf hb (fun n => h₂ (φ n))
  obtain ⟨u,hu₁,hu₂⟩ := passing_optimal hk hs a sa
  obtain ⟨v,hv₁,hv₂⟩ := passing_optimal hk hs b sb
  have heq := Measure.eq_of_ae_eq (hu u _ v _ hu₁ hv₁ hu₂ hv₂).2
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube a)).neg
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube b)).neg
  have hl := (decoderBox_limit hk hs y hf ha).2.sub (decoderBox_limit hk hs y hf hb).1
  have hle := ge_of_tendsto hl (b := (ε:ℝ)) (Eventually.of_forall fun n => by
    simpa only [Rat.cast_sub, Function.comp_apply] using
      (Rat.cast_le (K := ℝ)).mpr (hgap (φ n)))
  have ey := congrFun heq (y:ℝ)

  rw [ey, sub_self] at hle
  exact (not_le_of_gt ((Rat.cast_pos (K := ℝ)).mpr he)) hle

theorem collapse_iff_unique {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) :
    decoderCollapse k σ ↔
    ∀ a b c d : ℝ → ℝ, controlAdmissible σ a b → controlAdmissible σ c d →
      controlCost k σ a b = controlMinCost k σ → controlCost k σ c d = controlMinCost k σ →
      (∀ᵐ u ∂stdGauss, a ((σ:ℝ)*u) = c ((σ:ℝ)*u)) ∧ b =ᵐ[volume] d := by
  constructor
  · intro h _ _ _ _ ha hc hab hcd
    exact unique_of_decoderCollapse hk hs h ha hc hab hcd
  · intro hu y ε he N
    exact ((eventually_ge_atTop N).and (eventual_decoderSpread hk hs hu y ε he)).exists





/-- The finite test eventually succeeds for every input and precision exactly
when the optimal controls are essentially unique. -/
theorem tests_iff_unique {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) :
    (∀ y ε : ℚ, 0 < ε → ∀ᶠ p in atTop, decoderTest k σ y ε p = true) ↔
      UniqueControls k σ := by
  constructor
  · intro h
    apply (collapse_iff_unique hk hs).mp
    intro y ε he N
    obtain ⟨p,hp,hb⟩ := ((eventually_ge_atTop N).and (h y ε he)).exists
    exact ⟨p,hp,(decoderTest_iff k σ y ε p).mp hb⟩
  · intro hu y ε he
    exact (eventual_decoderSpread hk hs hu y ε he).mono
      fun p hp => (decoderTest_iff k σ y ε p).mpr hp

private theorem stage_radius_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    @FiniteRule.stageR (chosenFamily k σ hk hs) k σ p = (params k σ p).R := by
  unfold FiniteRule.stageR chosenFamily
  rw [FiniteRule.specialize_pick]
  rfl

private theorem selected_survives {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    ∀ i ≤ p, passes (adaptiveStage k σ) i (selectBits (adaptiveStage k σ) p) = true := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  rw [← tables_eq k σ hk hs]
  have e : selectBits (FiniteRule.tables k σ) p = FiniteRule.selString k σ p := by
    rw [FiniteRule.selString_eq_lexSelect hk' hs' p]
    exact prefixSearch_eq_lexSelect _ _ _ _ _ (FiniteRule.tests k σ) p
  intro i hi
  rw [e, FiniteRule.tests, FiniteRule.selString_eq_lexSelect hk' hs']
  exact lexSelect_mem_cumPass _ _ _ _ p i hi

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

/-- A finite stage either abstains or certifies a rational estimate for the
continuous representative of the optimal second action at y. -/
def recoverSecond (k σ y ε : ℚ) (p : ℕ) : Option ℚ :=
  if |y| ≤ (params k σ p).R ∧ (2:ℚ)^(-(p:ℤ))/32 ≤ ε/2 ∧
      decoderTest k σ y (ε/2) p = true then
    some (decoderBox k σ y p (selectBits (adaptiveStage k σ) p)).1
  else none

theorem recoverSecond_eventually {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hu : UniqueControls k σ) (y ε : ℚ) (he : 0 < ε) :
    ∀ᶠ p in atTop, ∃ q, recoverSecond k σ y ε p = some q := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  have hR := FiniteRule.tendsto_stageR_atTop ((Rat.cast_pos (K := ℝ)).mpr hk)
    ((Rat.cast_pos (K := ℝ)).mpr hs)
  have hsmall := tendsto_stageEta_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < (ε:ℝ)/2 by positivity))
  filter_upwards [tendsto_atTop.mp hR ⌈|y|⌉₊, hsmall,
    (tests_iff_unique hk hs).mpr hu y (ε/2) (by positivity)] with p hp h1 h2
  rw [stage_radius_eq k σ hk hs p] at hp
  have hy := (Nat.le_ceil |y|).trans (Nat.cast_le.mpr hp)
  have hd : (2:ℚ)^(-(p:ℤ))/32 ≤ ε/2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le_of_lt h1
  exact ⟨_, ite_eq_left ⟨hy,hd,h2⟩⟩



/-- Every successful answer bounds the second action of every passing stream.
Soundness of a returned answer does not assume uniqueness. -/
theorem recoverSecond_sound {k σ y ε q : ℚ} {p : ℕ} (hk : 0 < k) (hs : 0 < σ)
    (hout : recoverSecond k σ y ε p = some q) (s : ℕ → Bool)
    (hv : ∀ i, passes (adaptiveStage k σ) i s = true) :
    |(q:ℝ) - (-g_c (BParam σ) (HParam σ) (stringToCode s) y)| < (ε:ℝ) := by
  unfold recoverSecond at hout
  split at hout
  next h =>
    obtain ⟨hy,hd,ht⟩ := h
    have hq := Option.some.inj hout
    let t := selectBits (adaptiveStage k σ) p
    have hh := selected_survives hk hs p
    have hv' : ∀ i ≤ p, passes (adaptiveStage k σ) i s = true := fun i _ => hv i
    have hw := (decoderTest_iff k σ y (ε/2) p).mp ht
    have hst := (Rat.cast_lt (K := ℝ)).mpr (hw s t hv' hh)
    have hts := (Rat.cast_lt (K := ℝ)).mpr (hw t s hh hv')
    have hd' := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at hst hts hd'
    have hη : stageEta p ≤ (ε:ℝ)/2 := hd'
    have h1 := decoderBox_spec k σ y p s
    have h2 := decoderBox_spec k σ y p t
    have he := abs_lt.mp (stage_decoder_error hk hs p s y hy)
    change (decoderBox k σ y p t).1 = q at hq
    rw [← hq]
    have hle := h2.1.trans h2.2.1
    exact abs_lt.mpr ⟨by linarith only [h1.2.1, he.1, he.2, hη, hst],
      by linarith only [h1.1, hle, he.1, he.2, hη, hts]⟩
  next => contradiction

/-- Under essential uniqueness the search terminates for every rational
observation and positive rational tolerance. Its certificate applies to
the continuous version of the decoder, including at individual points. -/
theorem recoverSecond_correct {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hu : UniqueControls k σ) (y ε : ℚ) (he : 0 < ε) :
    ∃ p q, recoverSecond k σ y ε p = some q ∧
      ∀ a b : ℝ → ℝ, controlAdmissible σ a b →
        controlCost k σ a b = controlMinCost k σ →
        ∃ g : ℝ → ℝ, Continuous g ∧ b =ᵐ[volume] g ∧ |(q:ℝ) - g y| < (ε:ℝ) := by
  obtain ⟨p,q,hq⟩ := (recoverSecond_eventually hk hs hu y ε he).exists
  refine ⟨p,q,hq,?_⟩
  intro a b ha ho
  obtain ⟨s,hv,_,hb⟩ := (all_solutions k σ hk hs ha).mp ho
  refine ⟨fun z => -g_c (BParam σ) (HParam σ) (stringToCode s) z,
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg, ?_,
    recoverSecond_sound hk hs hq s hv⟩
  filter_upwards [hb] with z hz
  simpa only [neg_neg] using congrArg Neg.neg hz

end Witsenhausen.Numeric

