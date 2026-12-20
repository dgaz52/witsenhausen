module

public import Witsenhausen.Schedule

@[expose] public section


namespace Witsenhausen.FiniteRule

/-- Extend the original real-parameter estimates to a bundled table schedule. -/
noncomputable def fallback (k σ : ℝ) (p : ℕ) : Schedule k σ p where
  R := stageR k σ p
  T := stageT k σ p
  ρ := stageRho k σ p
  a := RationalTables.analyticStage k σ p
  hR := stageR_ge_two k σ p
  hT := Nat.cast_pos.mp (stageT_pos_real k σ p)
  hn := gridNu_pos k σ p
  hcut := fun hk hs => stageT_gt hk hs p
  tail := fun hk hs => stageR_T_tail_lt_eta hk hs p
  hm := stageM_ge k σ p
  hl := stageL_ge_one k σ p
  err := stageM_L_err_lt_eta k σ p
  hρ := stageRho_pos k σ p
  mesh := fun hk hs => four_mul_stageE_mul_stageRho_lt_eta hk hs p
  hu := u_cellWidth_le_rho k σ p
  ht := t_cellWidth_le_rho k σ p
  mass := fun i => ⟨wRat_nonneg k σ p i, wRat_le_uCellMass k σ p i,
    uCellMass_sub_wRat_lt k σ p i⟩
  effort := abs_aRat_sub_lt k σ p
  noise := abs_hRat_sub_lt k σ p

/-- Install a given schedule at one parameter pair without imposing any
requirements on how that schedule varies with the two parameters. -/
@[instance_reducible] noncomputable def specialize (k σ : ℝ) (d : ∀ p, Schedule k σ p) : Family where
  pick := fun k' σ' p =>
    if h : k = k' ∧ σ = σ' then h.1 ▸ h.2 ▸ d p
    else fallback k' σ' p

@[simp] theorem specialize_pick (k σ : ℝ) (d : ∀ p, Schedule k σ p) (p : ℕ) :
    (specialize k σ d).pick k σ p = d p := by
  unfold specialize
  dsimp only
  rw [dite_eq_left (show k = k ∧ σ = σ from ⟨rfl,rfl⟩)]

end Witsenhausen.FiniteRule


