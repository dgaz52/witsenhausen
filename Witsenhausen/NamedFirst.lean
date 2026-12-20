module
public import Witsenhausen.AxisControl
@[expose] public section
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

variable {k σ : ℝ} {f g : ℚ → ℚ}

theorem lower_exists (hk : 0 < k) (hf : Names f k) :
    ∃ n, 2*tol n ≤ f (tol n) := by
  obtain ⟨n,hn⟩ := (tol_limit.eventually
    (gt_mem_nhds (show 0 < k/3 by positivity))).exists
  refine ⟨n,(Rat.cast_le (K := ℝ)).mp ?_⟩
  push_cast
  linarith [(abs_le.mp (hf _ (tol_pos n))).1]

def lower (hk : 0 < k) (hf : Names f k) := tol (Nat.find (lower_exists hk hf))

theorem lower_spec (hk : 0 < k) (hf : Names f k) : 0 < lower hk hf ∧ (lower hk hf:ℝ) ≤ k := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.find_spec (lower_exists hk hf))
  push_cast at h
  unfold lower
  exact ⟨tol_pos _,by linarith [(abs_le.mp (hf _ (tol_pos (Nat.find (lower_exists hk hf))))).2]⟩

def scaleFloor (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) :=
  min (lower hk hf) (lower hs hg)

theorem scale_spec (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) :
    let m := scaleFloor hk hs hf hg
    0 < m ∧ (m:ℝ) ≤ k ∧ (m:ℝ) ≤ σ := by
  dsimp only [scaleFloor]
  rw [Rat.cast_min]
  exact ⟨lt_min (lower_spec hk hf).1 (lower_spec hs hg).1,
    (min_le_left _ _).trans (lower_spec hk hf).2,(min_le_right _ _).trans (lower_spec hs hg).2⟩

def checkRow (f g : ℚ → ℚ) (m ε : ℚ) (i : ℕ) :=
  let u := i.unpair
  let v := u.2.unpair
  let w := v.2.unpair
  let z := w.2.unpair
  trial f g m ε u.1 v.1 w.1 z.1 z.2

theorem checkRow_succeeds (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) {m ε : ℚ} (hm : 0 < m) (he : 0 < ε) :
    ∃ i, (checkRow f g m ε i).isSome = true := by
  let S := coarse g
  let C := controlCap m S
  obtain ⟨R,h,hcap⟩ := small_cap S m C hm he
  obtain ⟨j,hj⟩ := recurring hk hs hf hg
  obtain ⟨i,hi,hsafe⟩ := (hj.and_eventually (safe_eventual hm S C R h)).exists
  have hi' : ∃ᶠ n in atTop, shape f g n = shape f g i := by rw [hi]; exact hj
  have w := window hk hs hf hg i
  have he' := (Rat.cast_pos (K := ℝ)).mpr he
  obtain ⟨p,hp⟩ := ((grid_limit w.posL w.posT).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))).exists
  have hq : 2*gridError (axis f g f i) (axis f g g i) p < ε/2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    linarith
  obtain ⟨n,hn⟩ := (query_eventual hk hs hf hg hu hi' p).exists
  refine ⟨Nat.pair R (Nat.pair h (Nat.pair i (Nat.pair p n))),?_⟩
  simp only [checkRow,Nat.unpair_pair,trial]
  rw [ite_eq_left ⟨hsafe,hcap,hq⟩]
  exact hn

def firstTable (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (ε : ℚ) (he : 0 < ε) : Answer :=
  let h := checkRow_succeeds hk hs hf hg hu (scale_spec hk hs hf hg).1 he
  (checkRow f g (scaleFloor hk hs hf hg) ε (Nat.find h)).get (Nat.find_spec h)

theorem firstTable_correct (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (ε : ℚ) (he : 0 < ε)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    let A := firstTable hk hs hf hg hu ε he
    Measurable (A.first σ) ∧ (∫ u, (A.first σ (σ*u)-a (σ*u))^2 ∂stdGauss) < ε := by
  obtain ⟨hm,hk',hs'⟩ := scale_spec hk hs hf hg
  let h := checkRow_succeeds hk hs hf hg hu hm he
  have hv : checkRow f g (scaleFloor hk hs hf hg) ε (Nat.find h) =
      some (firstTable hk hs hf hg hu ε he) := (Option.some_get (Nat.find_spec h)).symm
  exact trial_sound hk hs hf hg hm hk' hs' hv ha ho

end Witsenhausen.Numeric.Named
