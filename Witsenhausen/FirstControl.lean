module

public import Witsenhausen.TableTransfer

@[expose] public section


namespace Witsenhausen.Numeric.Answer

/-- Evaluate the first *control*, using the row on the right at internal
endpoints. The zero state off the grid gives the control -x. -/
def firstControl (a : Answer) (σ x : ℚ) : ℚ :=
  (if |x/σ| ≤ a.R then
    a.rows[min ⌊(x/σ + a.R) / (2 * a.R / (a.rows.length:ℚ))⌋₊ (a.rows.length-1)]?.getD 0
   else 0) - x

private theorem floor_cast (y : ℚ) : ⌊(y:ℝ)⌋₊ = ⌊y⌋₊ := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, Nat.floor_lt' (Nat.succ_ne_zero _)]
    exact_mod_cast Nat.lt_succ_floor y
  · rw [← Nat.lt_succ_iff, Nat.floor_lt' (Nat.succ_ne_zero _)]
    have h := Nat.lt_succ_floor (y:ℝ)
    exact_mod_cast h

@[simp] theorem firstControl_cast (a : Answer) (σ x : ℚ) :
    (a.firstControl σ x : ℝ) = a.first σ x := by
  have h : ((x:ℝ)/σ ∈ Set.Icc (-(a.R:ℝ)) (a.R:ℝ)) ↔ |x/σ| ≤ (a.R:ℚ) := by
    rw [Set.mem_Icc, ← abs_le, ← Rat.cast_le (K := ℝ)]
    simp
  unfold firstControl first
  simp only [h, Rat.cast_sub]
  split
  · have e := floor_cast ((x/σ + a.R) / (2 * a.R / (a.rows.length:ℚ)))
    push_cast at e
    rw [e]
  · simp

/-- Real-valued first state with the left cell chosen at internal endpoints. -/
noncomputable def leftState (a : Answer) (σ x : ℝ) : ℝ :=
  if |x/σ| > a.R then 0 else
    ((a.rows[⌈(x/σ+a.R)*a.rows.length/(2*a.R)⌉₊ - 1]?.getD 0 : ℚ) : ℝ)

@[simp] theorem firstState_cast (a : Answer) (σ x : ℚ) :
    (a.firstState σ x : ℝ) = a.leftState σ x := by
  have h : (|(x:ℝ)/σ| > (a.R:ℝ)) ↔ |x/σ| > (a.R:ℚ) := by
    change (_ < _) ↔ (_ < _)
    rw [← Rat.cast_lt (K := ℝ)]
    simp
  unfold firstState leftState
  dsimp only
  simp only [h]
  split
  · simp
  · have e (y : ℚ) : ⌈(y:ℝ)⌉₊ = ⌈y⌉₊ := by
      apply le_antisymm
      · rw [Nat.ceil_le]; exact_mod_cast Nat.le_ceil y
      · rw [Nat.ceil_le]; exact_mod_cast Nat.le_ceil (y:ℝ)
    specialize e ((x/σ+a.R)*a.rows.length/(2*a.R))
    push_cast at e
    rw [e]

/-- The two row conventions can disagree only at the finitely many grid boundaries. -/
theorem first_boundary_finite (a : Answer) {σ : ℝ} (hs : 0 < σ)
    (hr : 0 < a.R) (hn : 0 < a.rows.length) :
    Set.Finite {x : ℝ | a.leftState σ x - x ≠ a.first σ x} := by
  let w := 2 * (a.R:ℝ) / (a.rows.length:ℝ)
  have hw : 0 < w := by unfold w; positivity
  refine (Set.finite_range (fun i : Fin (a.rows.length + 1) =>
    ((i.val:ℝ) * w - a.R) * σ)).subset ?_
  intro x hx
  change a.leftState σ x - x ≠ a.first σ x at hx
  unfold leftState first at hx
  simp only [Set.mem_Icc, ← abs_le] at hx
  by_cases ho : |x/σ| > a.R
  · rw [ite_eq_left ho, ite_eq_right (not_le.mpr ho)] at hx
    exact (hx rfl).elim
  have hi := le_of_not_gt ho
  rw [ite_eq_right ho, ite_eq_left hi] at hx
  let y := (x/σ + a.R) / w
  have he : (x/σ+a.R)*a.rows.length/(2*a.R) = y := by unfold y w; field_simp
  have hy : 0 ≤ y := div_nonneg (by linarith [(abs_le.mp hi).1]) hw.le
  have hu : y ≤ (a.rows.length:ℝ) := by
    rw [show y = _ from he.symm, div_le_iff₀ (by positivity)]
    nlinarith [(abs_le.mp hi).2]
  have hf := Nat.floor_le hy
  have hfn : ⌊y⌋₊ ≤ a.rows.length := by exact_mod_cast hf.trans hu
  have eq : (⌊y⌋₊:ℝ) = y := by
    by_contra h
    have hlt := lt_of_le_of_ne hf h
    have hceil : ⌈y⌉₊ = ⌊y⌋₊ + 1 :=
      Nat.ceil_eq_iff (Nat.succ_ne_zero _)
        |>.mpr ⟨by simpa using hlt, (Nat.lt_succ_floor y).le⟩
    have hfn' : ⌊y⌋₊ < a.rows.length := by exact_mod_cast hlt.trans_le hu
    rw [he,hceil,Nat.add_sub_cancel] at hx
    apply hx
    rw [show (x/σ + a.R) / (2 * a.R / (a.rows.length:ℝ)) = y from rfl,
      min_eq_left (by omega : ⌊y⌋₊ ≤ a.rows.length-1)]
  refine ⟨⟨⌊y⌋₊, Nat.lt_succ_of_le hfn⟩, ?_⟩
  dsimp only
  rw [eq]
  unfold y
  field_simp
  ring

end Witsenhausen.Numeric.Answer

