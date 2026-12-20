module
public import Witsenhausen.NamedDecoder
public import Witsenhausen.SampleDecoder
@[expose] public section

/-! Rational decoder tables for named real inputs. The spacing depends
on a rational upper bound for the source standard deviation. -/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

variable {k σ : ℝ} {f g : ℚ → ℚ}
  (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) (hu : Unique k σ)

/-- Sample every mesh point at half of the requested tolerance. -/
def sample (S : ℚ) (M : ℕ) (ε : ℚ) (he : 0 < ε) : SampledDecoder :=
  let D := sampleScale S M ε
  ⟨M,D,fun i => evaluate hk hs hf hg hu (samplePoint M D i) (ε/2) (by positivity)⟩

theorem sample_zero (S : ℚ) (M : ℕ) (ε : ℚ) (he : 0 < ε) (y : ℝ) (hy : (M:ℝ) < |y|) :
    (sample hk hs hf hg hu S M ε he).eval y = 0 := by
  simp [SampledDecoder.eval,sample,hy.not_ge]

private theorem mesh_coverage {M D : ℕ} (hd : 0 < D) {y : ℝ} (hy : |y| ≤ M) :
    let n := ⌊(y+M)*D⌋₊
    n ≤ 2*M*D ∧ |(samplePoint M D n : ℝ)| ≤ M ∧
      |(samplePoint M D n : ℝ)-y| ≤ 1/D := by
  intro n
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hn : (n:ℝ) ≤ (y+M)*D :=
    Nat.floor_le (mul_nonneg (by linarith) hd'.le)
  have hn' : (y+M)*D < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : (samplePoint M D n : ℝ) = n/(D:ℝ) - M := by
    unfold samplePoint
    push_cast
    rfl
  have hi := (div_le_iff₀ hd').mpr hn
  rw [he]
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · have h : (n:ℝ) ≤ 2*M*D := hn.trans (mul_le_mul_of_nonneg_right (by linarith) hd'.le)
    exact_mod_cast h
  · linarith [show 0 ≤ (n:ℝ)/D by positivity]
  · linarith
  · rw [abs_of_nonpos (by linarith : (n:ℝ)/D-M-y ≤ 0)]
    have h := (le_div_iff₀ hd').mpr hn'.le
    rw [add_div] at h
    linarith


private theorem sample_scale_bound (M : ℕ) (σ : ℚ) {ε : ℚ} (he : 0 < ε) :
    ((M:ℝ)+2*σ)^2 * (1/(sampleScale σ M ε : ℝ)) ≤ (ε:ℝ)/2 := by
  have hd : 0 < (sampleScale σ M ε : ℝ) := by unfold sampleScale; positivity
  have hp : 0 < (ε:ℝ) := by exact_mod_cast he
  have h : 2*((M:ℚ)+2*σ)^2/ε ≤ (sampleScale σ M ε : ℚ) := by
    unfold sampleScale
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (by linarith)
  have h' : 2*((M:ℝ)+2*σ)^2/ε ≤ (sampleScale σ M ε : ℝ) := by exact_mod_cast h
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hd]
  linarith only [(div_le_iff₀ hp).mp h']


theorem sample_path (S : ℚ) (hS : σ ≤ (S:ℝ)) (M : ℕ) (ε : ℚ) (he : 0 < ε)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ)
    (s : ℕ → Bool) (hp : ∀ i, stageTest k σ i s)
    (hb : ∀ᵐ y ∂volume, -b y = g_c (BParam σ) (HParam σ) (stringToCode s) y)
    (y : ℝ) (hy : |y| ≤ M) :
    |(sample hk hs hf hg hu S M ε he).eval y -
      (-g_c (BParam σ) (HParam σ) (stringToCode s) y)| ≤ (ε:ℝ) := by
  let D := sampleScale S M ε
  have hd : 0 < D := Nat.succ_pos _
  let n := ⌊(y+M)*D⌋₊
  obtain ⟨hi,hx,hxy⟩ := mesh_coverage hd hy
  let z := samplePoint M D n
  let d := g_c (BParam σ) (HParam σ) (stringToCode s)
  obtain ⟨v,hv,hb',herr⟩ := evaluate_correct hk hs hf hg hu z (ε/2) (by positivity) ha ho
  have eq : v = fun u => -d u := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ hv
      (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg
    filter_upwards [hb,hb'] with u h1 h2
    change v u = -g_c _ _ _ _
    rw [← h1,h2,neg_neg]
  rw [eq] at herr
  push_cast at herr
  have hcoef : ((M:ℝ)+2*σ)^2 ≤ ((M:ℝ)+2*S)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hl := (passing_decoder_lipschitz hk hs hp hx hy).trans
    ((mul_le_mul hcoef hxy (abs_nonneg _) (sq_nonneg _)).trans (sample_scale_bound M S he))
  have hh : (sample hk hs hf hg hu S M ε he).eval y =
      (evaluate hk hs hf hg hu z (ε/2) (by positivity) : ℝ) := by
    rw [SampledDecoder.eval, ite_eq_left
      (show |y| ≤ ((sample hk hs hf hg hu S M ε he).radius:ℝ) from hy)]
    change (evaluate hk hs hf hg hu (samplePoint M D (min n (2*M*D))) (ε/2)
      (by positivity) : ℝ) = _
    rw [min_eq_left hi]
  rw [hh]
  have ht := abs_sub_le (evaluate hk hs hf hg hu z (ε/2) (by positivity) : ℝ) (-d z) (-d y)
  rw [neg_sub_neg,abs_sub_comm (d y)] at ht
  exact ht.trans ((add_le_add herr.le hl).trans (by linarith))

theorem sample_correct (S : ℚ) (hS : σ ≤ (S:ℝ)) (M : ℕ) (ε : ℚ) (he : 0 < ε)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ) :
    ∃ v : ℝ → ℝ, Continuous v ∧ b =ᵐ[volume] v ∧
      ∀ y : ℝ, |y| ≤ M → |(sample hk hs hf hg hu S M ε he).eval y - v y| ≤ (ε:ℝ) := by
  obtain ⟨s,hp,_,hb⟩ := (all_optimal_controls hk hs ha).mp ho
  refine ⟨fun y => -g_c (BParam σ) (HParam σ) (stringToCode s) y,
    (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube s)).neg,?_,
    sample_path hk hs hf hg hu S hS M ε he ha ho s hp hb⟩
  filter_upwards [hb] with y hy
  rw [← hy,neg_neg]

theorem sample_sound (S : ℚ) (hS : σ ≤ (S:ℝ)) (M : ℕ) (ε : ℚ) (he : 0 < ε)
    {a b v : ℝ → ℝ} (ha : controlAdmissible σ a b)
    (ho : controlCost k σ a b = controlMinCost k σ)
    (hv : Continuous v) (hb : b =ᵐ[volume] v) (y : ℝ) (hy : |y| ≤ M) :
    |(sample hk hs hf hg hu S M ε he).eval y - v y| ≤ (ε:ℝ) := by
  obtain ⟨w,hw,hb',h⟩ := sample_correct hk hs hf hg hu S hS M ε he ha ho
  rw [Measure.eq_of_ae_eq (hb.symm.trans hb') hv hw]
  exact h y hy

theorem sample_bound (S : ℚ) (hS : σ ≤ (S:ℝ)) (M : ℕ) (ε : ℚ) (he : 0 < ε) (y : ℝ) :
    |(sample hk hs hf hg hu S M ε he).eval y| ≤ 2*|y| + BParam S + (ε:ℝ) := by
  rcases le_or_gt |y| (M:ℝ) with hy|hy
  · obtain ⟨a,b,ha,ho,_⟩ := (optimal_strategies_and_cost hk hs).2.2.2.2.1
    obtain ⟨s,hp,_,hb⟩ := (all_optimal_controls hk hs ha).mp ho
    have hu' := sample_path hk hs hf hg hu S hS M ε he ha ho s hp hb y hy
    have hb' : (BParam σ : ℝ) ≤ BParam S :=
      Nat.cast_le.mpr (Nat.ceil_mono (by linarith : 2+2*σ ≤ 2+2*(S:ℝ)))
    have hG : |g_c (BParam σ) (HParam σ) (stringToCode s) y| ≤ 2*|y| + BParam σ :=
      abs_clippedDecoder_le (BParam_nonneg σ) _ _ _ _
    have h := abs_sub_abs_le_abs_sub ((sample hk hs hf hg hu S M ε he).eval y)
      (-g_c (BParam σ) (HParam σ) (stringToCode s) y)
    rw [abs_neg] at h
    linarith
  · rw [sample_zero hk hs hf hg hu S M ε he y hy, abs_zero]
    positivity

end Witsenhausen.Numeric.Named

