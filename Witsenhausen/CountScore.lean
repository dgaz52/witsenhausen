module
public import Witsenhausen.PhysicalSelection
@[expose] public section

open Set
noncomputable section
namespace Witsenhausen.PhysicalSelection
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]

/-- Any fixed dense sequence can be used in place of the full compact cube.
The only operations on families of scalars are countable infimum and supremum. -/
def countScore (d : ℕ → X) (q : ℕ → X → ℝ) : ℕ → (X → ℝ) → ℝ
  | 0, h => sInf (range (fun j => h (d j)))
  | i+1, h => sSup (range (fun n : ℕ =>
      countScore d q i (fun x => h x + (n:ℝ)*(q i x - countScore d q i (q i)))))

theorem countScore_eq {d : ℕ → X} (hd : DenseRange d) {q : ℕ → X → ℝ}
    (hq : ∀ n, Continuous (q n)) (n : ℕ) (h : X → ℝ) (hh : Continuous h) :
    countScore d q n h = score q n h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨⟨a,_,ea⟩,hm⟩ := low_spec (K := univ) isCompact_univ univ_nonempty hh
    let S := range (fun j => h (d j))
    have hlow : low univ h ∈ lowerBounds S := by
      rintro _ ⟨j,rfl⟩
      exact hm _ (mem_univ _)
    have hb : BddBelow S := ⟨_,hlow⟩
    have hle (x : X) : sInf S ≤ h x :=
      hd.induction_on (p := fun y => sInf S ≤ h y) x (isClosed_le continuous_const hh)
        (fun j => csInf_le hb ⟨j,rfl⟩)
    exact le_antisymm ((hle a).trans ea.le) (le_csInf (range_nonempty _) hlow)
  | succ i ih =>
    rw [countScore, score, ih _ (hq i)]
    apply congrArg sSup
    apply congrArg range
    funext m
    exact ih _ (hh.add (continuous_const.mul ((hq i).sub continuous_const)))

end Witsenhausen.PhysicalSelection
