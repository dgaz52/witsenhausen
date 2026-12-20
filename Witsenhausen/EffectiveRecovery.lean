module

public import Witsenhausen.CombineRecovery
public import Witsenhausen.SampleDecoder
public import Witsenhausen.MeasurablePolicy

@[expose] public section

/-!
# Certified recovery on positive rational parameters

The list procedure terminates without uniqueness. The single-pair
procedure uses essential uniqueness only for its termination proof.
The finite test can also be run when uniqueness is unknown. In that
case a successful answer still certifies both actions and their cost.
-/

open MeasureTheory Filter
namespace Witsenhausen.Numeric

theorem coverage_exists {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε) :
    ∃ p, (coverAt k σ ε p).isSome = true := by
  obtain ⟨p,hp⟩ := (coverAt_eventually hk hs he).exists
  exact ⟨p,Option.isSome_iff_exists.mpr ⟨_,hp⟩⟩

/-- Search the computable budget until the entire optimum set is covered. -/
def cover (k σ ε : ℚ) (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε) : List Answer :=
  let h := coverage_exists hk hs he
  (coverAt k σ ε (Nat.find h)).get (Nat.find_spec h)

theorem cover_correct (k σ ε : ℚ) (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε) :
    ∀ a b, controlAdmissible σ a b → controlCost k σ a b = controlMinCost k σ →
      ∃ A ∈ cover k σ ε hk hs he, jointError σ (A.first σ) A.second a b < ε := by
  let h := coverage_exists hk hs he
  have hv : coverAt k σ ε (Nat.find h) = some (cover k σ ε hk hs he) :=
    (Option.some_get (Nat.find_spec h)).symm
  exact (coverAt_sound hk hs hv).2

structure Recovered where
  firstTable : Answer
  secondTable : SampledDecoder

def Recovered.evalRat (r : Recovered) (σ x y : ℚ) : ℚ × ℚ :=
  (r.firstTable.firstControl σ x,r.secondTable.evalRat y)

theorem Recovered.evalRat_correct (r : Recovered) (σ x y : ℚ) :
    ((r.evalRat σ x y).1 : ℝ) = r.firstTable.first σ x ∧
    ((r.evalRat σ x y).2 : ℝ) = r.secondTable.eval y :=
  ⟨Answer.firstControl_cast _ _ _,SampledDecoder.evalRat_eq _ _⟩

def pairTolerance (k σ ε : ℚ) : ℚ :=
  min ε (ε / (2*(1+2*(k*σ^2+1)/ε)*(k+2)))

theorem pairTolerance_pos {k σ ε : ℚ} (hk : 0 < k) (he : 0 < ε) :
    0 < pairTolerance k σ ε := by
  unfold pairTolerance
  positivity

def recoverAt (k σ ε : ℚ) (p : ℕ) : Option Recovered :=
  let δ := pairTolerance k σ ε
  match recoverFirst k σ (firstTolerance k σ δ) p,
        sampleDecoder k σ (sampleRadius k σ δ) (sampleTolerance δ) p with
  | some A, some B => some ⟨A,B⟩
  | _,_ => none

def Recovered.Correct (r : Recovered) (k σ ε : ℚ) : Prop :=
  let a := r.firstTable.first σ
  let b := r.secondTable.eval
  controlAdmissible σ a b ∧
  controlCost k σ a b < controlMinCost k σ + ε ∧
  ∀ f g, controlAdmissible σ f g → controlCost k σ f g = controlMinCost k σ →
    jointError σ a b f g < ε

theorem recoverAt_sound {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε)
    {p : ℕ} {r : Recovered} (h : recoverAt k σ ε p = some r) :
    r.Correct k σ ε := by
  let δ := pairTolerance k σ ε
  have hd : 0 < δ := pairTolerance_pos hk he
  have ht := sampleTolerance_pos hd
  unfold recoverAt at h
  dsimp only at h
  split at h
  next A B hA hB =>
    obtain rfl := Option.some.inj h
    obtain ⟨a,b,ha,ho,_⟩ := (solve_correct k σ hk hs).2.2.2.2.1
    obtain ⟨s,hv,_⟩ := (all_solutions k σ hk hs ha).mp ho
    have hb := sampleDecoder_bound hk hs ht hB s hv
    obtain ⟨hm,hp,_⟩ := recoverFirst_sound hk hs hA ha ho
    have had : controlAdmissible σ (A.first σ) B.eval :=
      replace_second (B := (BParam σ:ℝ) + sampleTolerance δ)
        (policyList_sound hk hs hp hm).2.1 B.measurable (fun y => by
          rw [← add_assoc]; exact hb y)
    have hnear := sampleDecoder_sound hk hs ht hB
    have hc : (δ : ℝ) = min (ε:ℝ)
        ((ε:ℝ) / (2*(1+2*((k:ℝ)*σ^2+1)/ε)*(k+2))) := by
      unfold δ pairTolerance
      push_cast
      rfl
    refine ⟨had,?_,?_⟩
    · apply joint_cost_tolerance (Rat.cast_nonneg.mpr hk.le) (Rat.cast_pos.mpr he) had ha ho
      exact (combine_certificates hk hs hd hA hb hnear ha ho).le.trans (hc.le.trans (min_le_right _ _))
    · intro f g hf hg
      exact (combine_certificates hk hs hd hA hb hnear hf hg).trans_le
        (hc.le.trans (min_le_left _ _))
  next => contradiction

theorem recoverAt_eventually {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε)
    (hu : UniqueControls k σ) : ∀ᶠ p in atTop, (recoverAt k σ ε p).isSome = true := by
  let δ := pairTolerance k σ ε
  have hd : 0 < δ := pairTolerance_pos hk he
  filter_upwards [recoverFirst_eventually hk hs hu (firstTolerance_pos k σ hd),
    sampleDecoder_eventually hk hs hu (sampleRadius k σ δ) _ (sampleTolerance_pos hd)]
    with p ⟨A,hA⟩ ⟨B,hB⟩
  simp only [recoverAt,δ] at hA hB ⊢
  rw [hA,hB]
  rfl

/-- The proof of uniqueness supplies termination and contributes no input data. -/
def recover (k σ ε : ℚ) (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε)
    (hu : UniqueControls k σ) : Recovered :=
  let h := (recoverAt_eventually hk hs he hu).exists
  (recoverAt k σ ε (Nat.find h)).get (Nat.find_spec h)

theorem recover_correct (k σ ε : ℚ) (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε)
    (hu : UniqueControls k σ) :
    (recover k σ ε hk hs he hu).Correct k σ ε := by
  let h := (recoverAt_eventually hk hs he hu).exists
  have hv : recoverAt k σ ε (Nat.find h) = some (recover k σ ε hk hs he hu) :=
    (Option.some_get (Nat.find_spec h)).symm
  exact recoverAt_sound hk hs he hv

end Witsenhausen.Numeric
