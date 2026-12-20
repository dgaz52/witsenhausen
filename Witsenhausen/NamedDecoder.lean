module
public import Witsenhausen.NamedCollapse
@[expose] public section

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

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


def attempt (f g : ℚ → ℚ) (y ε : ℚ) (j p : ℕ) : Option ℚ :=
  let l := axis f g f j
  let τ := axis f g g j
  let w := words f g l τ p
  if |y| ≤ (params l τ p).R ∧ (2:ℚ)^(-(p:ℤ))/32 ≤ ε/2 ∧
      (∀ s ∈ w, ∀ t ∈ w, (decoderBox l τ y p s).2 - (decoderBox l τ y p t).1 < ε/2)
  then w.head?.map fun t => (decoderBox l τ y p t).1 else none

variable {k σ : ℝ} {f g : ℚ → ℚ}

theorem attempt_sound (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    {j p : ℕ} {y ε q : ℚ} (hout : attempt f g y ε j p = some q)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ v, Continuous v ∧ b =ᵐ[volume] v ∧ |(q:ℝ) - v y| < (ε:ℝ) := by
  obtain ⟨s,hv,hb⟩ := (optimal_iff_path hk hs hf hg ha).mp ho
  let l := axis f g f j
  let τ := axis f g g j
  refine ⟨fun z => -g_c (BParam τ) (HParam τ) (stringToCode s) z,
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg,?_,?_⟩
  · filter_upwards [(hb j).2] with z hz
    rw [← hz,neg_neg]
  dsimp only [attempt] at hout
  split at hout
  next h =>
    obtain ⟨hy,hd,ht⟩ := h
    obtain ⟨t,hh,hq⟩ := Option.map_eq_some_iff.mp hout
    have ht' := List.mem_of_mem_head? (show t ∈ (words f g l τ p).head? from hh)
    obtain ⟨u,hu,heq⟩ := word_of_path hv l τ p
    have e : decoderBox l τ y p u = decoderBox l τ y p s := by
      dsimp only [decoderBox]
      rw [heq]
    have hst := (Rat.cast_lt (K := ℝ)).mpr (ht u hu t ht')
    have hts := (Rat.cast_lt (K := ℝ)).mpr (ht t ht' u hu)
    have hd' := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at hst hts hd'
    unfold l τ at e
    rw [e] at hst hts
    have hη : stageEta p ≤ (ε:ℝ)/2 := hd'
    have h1 := decoderBox_spec l τ y p s
    have h2 := decoderBox_spec l τ y p t
    have w := window hk hs hf hg j
    have he := abs_lt.mp (stage_decoder_error w.posL w.posT p s y hy)
    rw [← hq]
    have hle := h2.1.trans h2.2.1
    exact abs_lt.mpr ⟨by linarith only [h1.2.1, he.1, he.2, hη, hst],
      by linarith only [h1.1, hle, he.1, he.2, hη, hts]⟩
  next => contradiction


def probe (f g : ℚ → ℚ) (y ε : ℚ) (n : ℕ) :=
  attempt f g y ε n.unpair.1 n.unpair.2

theorem succeeds (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (y ε : ℚ) (he : 0 < ε) :
    ∃ n, (probe f g y ε n).isSome = true := by
  obtain ⟨j,hj⟩ := recurring hk hs hf hg
  have w := window hk hs hf hg j
  let l := axis f g f j
  let τ := axis f g g j
  let _ : FiniteRule.Family := chosenFamily l τ w.posL w.posT
  have hR := FiniteRule.tendsto_stageR_atTop ((Rat.cast_pos (K := ℝ)).mpr w.posL)
    ((Rat.cast_pos (K := ℝ)).mpr w.posT)
  have hsmall := tendsto_stageEta_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < (ε:ℝ)/2 by positivity))
  obtain ⟨p,hp,hd,hc⟩ := ((tendsto_atTop.mp hR ⌈|y|⌉₊).and
    (hsmall.and (collapse hk hs hf hg hu hj y (ε/2) (by positivity)))).exists
  rw [stage_radius_eq _ _ w.posL w.posT p] at hp
  have hy := (Nat.le_ceil |y|).trans (Nat.cast_le.mpr hp)
  have hη : (2:ℚ)^(-(p:ℤ))/32 ≤ ε/2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le_of_lt hd
  obtain ⟨a,b,ha,ho,_⟩ := (optimal_strategies_and_cost hk hs).2.2.2.2.1
  obtain ⟨s,hv,_⟩ := (optimal_iff_path hk hs hf hg ha).mp ho
  obtain ⟨t,ht,_⟩ := word_of_path hv l τ p
  refine ⟨Nat.pair j p,?_⟩
  simp only [probe,Nat.unpair_pair,attempt]
  rw [ite_eq_left ⟨hy,hη,hc⟩]
  simpa using List.ne_nil_of_mem ht

def evaluate (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (y ε : ℚ) (he : 0 < ε) : ℚ :=
  let h := succeeds hk hs hf hg hu y ε he
  (probe f g y ε (Nat.find h)).get (Nat.find_spec h)

theorem evaluate_correct (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (y ε : ℚ) (he : 0 < ε)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ v, Continuous v ∧ b =ᵐ[volume] v ∧
      |(evaluate hk hs hf hg hu y ε he:ℝ) - v y| < (ε:ℝ) := by
  let h := succeeds hk hs hf hg hu y ε he
  have hv : probe f g y ε (Nat.find h) = some (evaluate hk hs hf hg hu y ε he) :=
    (Option.some_get (Nat.find_spec h)).symm
  exact attempt_sound hk hs hf hg hv ha ho

end Witsenhausen.Numeric.Named
