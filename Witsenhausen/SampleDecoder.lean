module
public import Witsenhausen.PolicyRecovery
public import Witsenhausen.PosteriorSlope
@[expose] public section

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open RationalTables

/-! An executable rational decoder table for additive second actions.
Outside the sampled interval the action is zero. -/

structure SampledDecoder where
  radius : ℕ
  scale : ℕ
  value : Fin (2*radius*scale+1) → ℚ

def SampledDecoder.atIndex (b : SampledDecoder) (i : ℕ) : ℚ :=
  b.value ⟨min i (2*b.radius*b.scale), Nat.lt_succ_of_le (min_le_right _ _)⟩

def SampledDecoder.evalRat (b : SampledDecoder) (y : ℚ) : ℚ :=
  if |y| ≤ b.radius then b.atIndex ⌊(y+b.radius)*b.scale⌋₊ else 0

noncomputable def SampledDecoder.eval (b : SampledDecoder) (y : ℝ) : ℝ :=
  if |y| ≤ b.radius then (b.atIndex ⌊(y+b.radius)*b.scale⌋₊ : ℝ) else 0

theorem SampledDecoder.measurable (b : SampledDecoder) : Measurable b.eval := by
  have hm : Measurable (fun i : ℕ => (b.atIndex i : ℝ)) := measurable_of_countable _
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (hm.comp ((show Monotone (fun x : ℝ => ⌊x⌋₊) from fun _ _ h => Nat.floor_mono h).measurable.comp
      (show Measurable (fun y : ℝ => (y+b.radius)*b.scale) by fun_prop)))
    measurable_const

def sampleScale (σ : ℚ) (M : ℕ) (ε : ℚ) : ℕ := ⌈2*((M:ℚ)+2*σ)^2/ε⌉₊ + 1

def samplePoint (M D i : ℕ) : ℚ := (i:ℚ)/D - M

def sampleDecoder (k σ : ℚ) (M : ℕ) (ε : ℚ) (p : ℕ) : Option SampledDecoder :=
  let D := sampleScale σ M ε
  let row := fun i : Fin (2*M*D+1) => recoverSecond k σ (samplePoint M D i) (ε/2) p
  if ∀ i, (row i).isSome then some ⟨M,D,fun i => (row i).getD 0⟩ else none

theorem sampleDecoder_eventually {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hu : UniqueControls k σ) (M : ℕ) (ε : ℚ) (he : 0 < ε) :
    ∀ᶠ p in atTop, ∃ b, sampleDecoder k σ M ε p = some b := by
  let D := sampleScale σ M ε
  have h : ∀ᶠ p in atTop, ∀ i : Fin (2*M*D+1),
      (recoverSecond k σ (samplePoint M D i) (ε/2) p).isSome = true := by
    apply eventually_all.mpr
    intro i
    simp only [Option.isSome_iff_exists]
    exact recoverSecond_eventually hk hs hu _ _ (by positivity)
  filter_upwards [h] with p hp
  unfold sampleDecoder
  dsimp only
  rw [ite_eq_left hp]
  exact ⟨_,rfl⟩

private theorem sample_passes {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (s : ℕ → Bool) (hv : ∀ i, passes (adaptiveStage k σ) i s = true) :
    ∀ i, stageTest k σ i s := by
  let _ : FiniteRule.Family := chosenFamily k σ hk hs
  rw [← tables_eq k σ hk hs] at hv
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  exact (stageTest_optimal_iff hk' hs' s).mp ((FiniteRule.stageTest_optimal_iff hk' hs' s).mpr
    (fun i => (FiniteRule.tests k σ i s).mp (hv i)))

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


theorem SampledDecoder.evalRat_eq (b : SampledDecoder) (y : ℚ) :
    (b.evalRat y : ℝ) = b.eval y := by
  unfold evalRat eval
  by_cases h : |y| ≤ b.radius
  · have hr : |(y:ℝ)| ≤ b.radius := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_left hr]
    have hp : 0 ≤ (y+b.radius)*b.scale := mul_nonneg
      (by linarith [(abs_le.mp h).1]) (by positivity)
    have he : ⌊((y:ℝ)+b.radius)*b.scale⌋₊ = ⌊(y+b.radius)*b.scale⌋₊ := by
      apply (Nat.floor_eq_iff (by exact_mod_cast hp : 0 ≤ ((y:ℝ)+b.radius)*b.scale)).mpr
      exact ⟨by exact_mod_cast Nat.floor_le hp, by exact_mod_cast Nat.lt_floor_add_one ((y+b.radius)*b.scale)⟩
    rw [he]
  · have hr : ¬ |(y:ℝ)| ≤ b.radius := by exact_mod_cast h
    simp [h,hr]

private theorem sample_shape {k σ ε : ℚ} {M p : ℕ} {b : SampledDecoder}
    (hout : sampleDecoder k σ M ε p = some b) :
    b.radius = M ∧ b.scale = sampleScale σ M ε ∧
      ∀ i : ℕ, i ≤ 2*M*sampleScale σ M ε →
      recoverSecond k σ (samplePoint M (sampleScale σ M ε) i) (ε/2) p = some (b.atIndex i) := by
  unfold sampleDecoder at hout
  dsimp only at hout
  split at hout
  next h =>
    have hb := Option.some.inj hout
    subst b
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (h ⟨i, Nat.lt_succ_of_le hi⟩)
    simp only [SampledDecoder.atIndex, min_eq_left hi]
    rw [hq]
    rfl
  next => contradiction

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

theorem sampleDecoder_sound {k σ ε : ℚ} {M p : ℕ} {b : SampledDecoder}
    (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε) (hout : sampleDecoder k σ M ε p = some b)
    (s : ℕ → Bool) (hv : ∀ i, passes (adaptiveStage k σ) i s = true)
    (y : ℝ) (hy : |y| ≤ M) :
    |b.eval y - (-g_c (BParam σ) (HParam σ) (stringToCode s) y)| ≤ (ε:ℝ) := by
  obtain ⟨hr,hd,hat⟩ := sample_shape hout
  let D := sampleScale σ M ε
  have hp : 0 < D := Nat.succ_pos _
  let n := ⌊(y+M)*D⌋₊
  obtain ⟨hi,hx,hxy⟩ := mesh_coverage hp hy
  have h1 := recoverSecond_sound hk hs (hat n hi) s hv
  push_cast at h1
  have h2 := (passing_decoder_lipschitz ((Rat.cast_pos (K := ℝ)).mpr hk)
    ((Rat.cast_pos (K := ℝ)).mpr hs) (sample_passes hk hs s hv) hx hy).trans
      ((mul_le_mul_of_nonneg_left hxy (sq_nonneg _)).trans (sample_scale_bound M σ he))
  unfold SampledDecoder.eval
  rw [hr,hd,ite_eq_left hy]
  let g := g_c (BParam σ) (HParam σ) (stringToCode s)
  have h3 := abs_sub_le (b.atIndex n : ℝ) (-g (samplePoint M D n)) (-g y)
  rw [neg_sub_neg, abs_sub_comm (g y)] at h3
  change |(b.atIndex n : ℝ) - (-g y)| ≤ _
  exact h3.trans ((add_le_add h1.le h2).trans (by linarith))

theorem sampleDecoder_zero {k σ ε : ℚ} {M p : ℕ} {b : SampledDecoder}
    (hout : sampleDecoder k σ M ε p = some b) (y : ℝ) (hy : (M:ℝ) < |y|) :
    b.eval y = 0 := by
  simp [SampledDecoder.eval, (sample_shape hout).1, hy.not_ge]

theorem sampleDecoder_bound {k σ ε : ℚ} {M p : ℕ} {b : SampledDecoder}
    (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε) (hout : sampleDecoder k σ M ε p = some b)
    (s : ℕ → Bool) (hv : ∀ i, passes (adaptiveStage k σ) i s = true) (y : ℝ) :
    |b.eval y| ≤ 2*|y| + BParam σ + (ε:ℝ) := by
  rcases le_or_gt |y| (M:ℝ) with hy|hy
  · have hu := sampleDecoder_sound hk hs he hout s hv y hy
    have hg : |g_c (BParam σ) (HParam σ) (stringToCode s) y| ≤ 2*|y| + BParam σ :=
      abs_clippedDecoder_le (BParam_nonneg σ) _ _ _ _
    have h := abs_sub_abs_le_abs_sub (b.eval y)
      (-g_c (BParam σ) (HParam σ) (stringToCode s) y)
    rw [abs_neg] at h
    linarith
  · rw [sampleDecoder_zero hout y hy, abs_zero]
    positivity

end Witsenhausen.Numeric

