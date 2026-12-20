module

public import Witsenhausen.CodeDiscretization

@[expose] public section

namespace Witsenhausen.RationalTables
variable {t : ℕ}
def minimum (ht : 0 < t) (f : Fin t → ℚ) : ℚ :=
  Finset.univ.inf' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ f

theorem minimum_le (ht : 0 < t) (f : Fin t → ℚ) (j : Fin t) :
    minimum ht f ≤ f j :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem attainable (ht : 0 < t) (f : Fin t → ℚ) :
    (Finset.univ.filter fun j => f j = minimum ht f).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.univ : Finset (Fin t)).Nonempty from ⟨⟨0, ht⟩, Finset.mem_univ _⟩) f
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩

def action (ht : 0 < t) (f : Fin t → ℚ) : Fin t :=
  let v := minimum ht f
  (Finset.univ.filter fun j => f j = v).min' (by simpa [v] using attainable ht f)

theorem action_eq (ht : 0 < t) (f : Fin t → ℚ) :
    f (action ht f) = minimum ht f := by
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (attainable ht f))).2

theorem action_first (ht : 0 < t) (f : Fin t → ℚ) (j : Fin t)
    (hj : f j ≤ f (action ht f)) : action ht f ≤ j := by
  rw [action_eq ht f] at hj
  exact Finset.min'_le (Finset.univ.filter fun i => f i = minimum ht f) j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, le_antisymm hj (minimum_le ht f j)⟩)

end Witsenhausen.RationalTables
