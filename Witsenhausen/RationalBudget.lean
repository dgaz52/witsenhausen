module

public import Witsenhausen.CertifiedPath
public import Witsenhausen.RateDecay

@[expose] public section

/-!
# A rational stopping test for coverage of all optimal policies

The test uses the cutoffs and integer square root. The guarantee applies
to a list as a whole, allowing different rows for different optimal pairs.
-/

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open FiniteRule
set_option linter.concreteInstances false

def etaQ (p : ℕ) : ℚ := (2:ℚ)^(-(p:ℤ))/32

def shiftQ (k : ℚ) (p : ℕ) : ℚ := sqrtFloor (etaQ p / k) p + 1/2^p

def capQ (k σ : ℚ) (p : ℕ) : ℚ := ((12 + 2*((params k σ p).B:ℚ)^2) / k) + 1

def rowBudgetQ (k σ : ℚ) (p : ℕ) : ℚ :=
  let H := shiftQ k p
  let A := ((params k σ p).T:ℚ) + 2*H
  2*A*(4*A*H/σ + 4*H) + (24*σ^2 + 4*(capQ k σ p)^2)*etaQ p

def budgetQ (k σ : ℚ) (p : ℕ) : ℚ :=
  let z := params k σ p
  let K := 8*σ + 4 + (4*capQ k σ p + 2*(z.B:ℚ))
  let L := ((z.T:ℚ) + z.R + 2*σ)^2
  let b := rowBudgetQ k σ p
  b + (2*etaQ p^2 + 2*L^2*b + 6*K^2*etaQ p)

theorem etaQ_cast (p : ℕ) : (etaQ p : ℝ) = stageEta p := by
  unfold etaQ stageEta
  push_cast
  rfl

theorem shiftQ_spec {k : ℚ} (hk : 0 < k) (p : ℕ) :
    Real.sqrt (stageEta p / k) ≤ (shiftQ k p : ℝ) ∧
    (shiftQ k p : ℝ) ≤ Real.sqrt (stageEta p / k) + 32 * stageEta p := by
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have he := stageEta_pos p
  have h := floor_bounds (etaQ p / k) p
  rw [Rat.cast_div,etaQ_cast, max_eq_right (by positivity)] at h
  have h0 : 0 ≤ (sqrtFloor (etaQ p / k) p : ℝ) := by unfold sqrtFloor; positivity
  unfold shiftQ
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity,h.2⟩,?_⟩
  have h1 := (Real.le_sqrt h0 (by positivity)).mpr h.1
  have e : 1/(2:ℝ)^p = 32*stageEta p := by
    unfold stageEta
    rw [zpow_neg, zpow_natCast,one_div]
    ring
  exact add_le_add h1 e.le

private theorem capQ_cast (k σ : ℚ) (p : ℕ) :
    (capQ k σ p : ℝ) = (DParam σ + 4) / k + 1 := by
  unfold capQ DParam
  rw [params_B]
  push_cast
  ring

private theorem capQ_spec {k : ℚ} (hk : 0 < k) (σ : ℚ) (p : ℕ) :
    Real.sqrt ((DParam σ + 4) / k) ≤ (capQ k σ p : ℝ) := by
  rw [capQ_cast]
  have := DParam_pos σ
  have := (Rat.cast_pos (K := ℝ)).mpr hk
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg ((DParam σ + 4) / k)]⟩

theorem grid_cast (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    (params k σ p).T = @FiniteRule.stageT (chosenFamily k σ hk hs) k σ p ∧
    (params k σ p).R = @FiniteRule.stageR (chosenFamily k σ hk hs) k σ p := by
  unfold FiniteRule.stageT FiniteRule.stageR chosenFamily
  rw [specialize_pick]
  exact ⟨rfl,rfl⟩

theorem budgetQ_spec {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    pathBudget k σ hk hs p ≤ (budgetQ k σ p : ℝ) := by
  let _ : Family := chosenFamily k σ hk hs
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  have he := stageEta_pos p
  have hD := DParam_pos σ
  have hc := capQ_spec hk σ p
  have hh := (shiftQ_spec hk p).1
  have hh0 := (Real.sqrt_nonneg _).trans hh
  have hc0 := (Real.sqrt_nonneg _).trans hc
  have htail : Real.exp (-((FiniteRule.stageR k σ p:ℝ)^2)/4) ≤ stageEta p := by
    apply le_trans _ (FiniteRule.stageR_T_tail_lt_eta hk' hs' p).le
    apply le_mul_of_one_le_left (Real.exp_pos _).le
    linarith [mul_nonneg hk'.le (sq_nonneg (σ:ℝ)),sq_nonneg (FiniteRule.stageT k σ p : ℝ),
      sq_nonneg (BParam σ : ℝ)]
  have ha : max (FiniteRule.stageT k σ p : ℝ)
      (2*((σ:ℝ)*FiniteRule.stageR k σ p + Real.sqrt (stageEta p / k)) + Real.sqrt (DParam σ / k)) ≤
        (FiniteRule.stageT k σ p : ℝ) + 2*(shiftQ k p : ℝ) := by
    apply max_le <;> linarith [FiniteRule.stageT_gt hk' hs' p]
  have hr : rowBound k σ p ≤ (rowBudgetQ k σ p : ℝ) := by
    unfold rowBound rowBudgetQ
    dsimp only
    rw [(grid_cast k σ hk hs p).1]
    push_cast
    rw [etaQ_cast]
    have hle : Real.sqrt (DParam σ / k) ≤ (capQ k σ p : ℝ) := by
      apply le_trans _ hc
      gcongr
      linarith
    gcongr
  have hr0 : 0 ≤ rowBound k σ p := by unfold rowBound; dsimp only; positivity
  have hr' := hr0.trans hr
  have hw : (1:ℝ) ≤ FiniteRule.stageW k σ p := by exact_mod_cast FiniteRule.stageW_pos k σ p
  have hd := div_le_self he.le (by linarith : 1 ≤ 2*(FiniteRule.stageW k σ p:ℝ))
  unfold pathBudget jointBound budgetQ
  dsimp only
  rw [(grid_cast k σ hk hs p).1,(grid_cast k σ hk hs p).2, params_B]
  unfold FiniteRule.stageS
  push_cast
  rw [etaQ_cast]
  gcongr


theorem rapid_shiftQ {k : ℚ} (hk : 0 < k) : Rapid (fun p => (shiftQ k p : ℝ)) := by
  refine (((Rapid.eta.div k).sqrt).add (Rapid.eta.scale 32)).smaller ?_
  exact Eventually.of_forall fun p =>
    ⟨(Real.sqrt_nonneg _).trans (shiftQ_spec hk p).1,(shiftQ_spec hk p).2⟩

theorem rapid_budgetQ {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) :
    Rapid (fun p => (budgetQ k σ p : ℝ)) := by
  let _ : Family := chosenFamily k σ hk hs
  let C : ℝ := spaceConstant k σ (ceilQ (2+2*σ))
  let S := fun p => (FiniteRule.stageS k σ p:ℝ)
  let H := fun p => (shiftQ k p : ℝ)
  let A := fun p => (FiniteRule.stageT k σ p:ℝ) + 2*H p
  let D := (DParam σ + 4) / (k:ℝ) + 1
  let U := fun p => S p + 2*(σ:ℝ)
  let K := 8*(σ:ℝ)+4+(4*D+2*(BParam σ:ℝ))
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  have hh : Rapid H := rapid_shiftQ hk
  have hh0 (p) : 0 ≤ H p := (Real.sqrt_nonneg _).trans (shiftQ_spec hk p).1
  have ha0 (p) : 0 ≤ A p := by unfold A; have := hh0 p; positivity
  have hb (p : ℕ) : S p ≤ C*((p:ℝ)+1) := by
    have h := chosen_stage_growth k σ hk hs p
    have hl : FiniteRule.stageS k σ p ≤ spaceConstant k σ (ceilQ (2+2*σ))*(p+1) := by
      change (FiniteRule.stageS k σ p + 1)^2 ≤ _ at h
      nlinarith
    unfold S C
    exact_mod_cast hl
  have ha : ∀ᶠ p in atTop, 0 ≤ A p ∧ A p ≤ (C+2)*((p:ℝ)+1) := by
    have ht : Tendsto H atTop (𝓝 0) := by simpa using hh 0
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with p hp
    have ht' : (FiniteRule.stageT k σ p : ℝ) ≤ S p := by simp [S,FiniteRule.stageS]
    refine ⟨ha0 p,?_⟩
    unfold A
    linarith [hb p,Nat.cast_nonneg (α := ℝ) p]
  have hu : ∀ᶠ p in atTop, 0 ≤ U p ∧ U p ≤ (C+2*(σ:ℝ))*((p:ℝ)+1) := by
    refine Eventually.of_forall fun p => ?_
    unfold U S
    exact ⟨by positivity,by nlinarith [hb p,mul_nonneg hs'.le (Nat.cast_nonneg (α := ℝ) p)]⟩
  have hr : Rapid (fun p => (rowBudgetQ k σ p:ℝ)) := by
    have hah := hh.linear hh0 (C+2) ha
    have h1 := ((hah.scale 4).div σ).add (hh.scale 4)
    have h2 := h1.linear (fun p => by have := ha0 p; have := hh0 p; positivity) (C+2) ha
    have h3 := (h2.scale 2).add (Rapid.eta.scale (24*(σ:ℝ)^2+4*D^2))
    have eq (p) : ((params k σ p).T : ℝ) = FiniteRule.stageT k σ p := by
      rw [(grid_cast k σ hk hs p).1]
    unfold rowBudgetQ
    dsimp only
    push_cast
    simp only [eq,capQ_cast,etaQ_cast,mul_assoc,A,D,H] at h3 ⊢
    exact h3
  have hr0 (p : ℕ) : 0 ≤ (rowBudgetQ k σ p : ℝ) := by
    have := hh0 p
    have := stageEta_pos p
    unfold H at *
    unfold rowBudgetQ
    dsimp only
    push_cast
    rw [etaQ_cast]
    positivity
  have hd : Rapid (fun p => (stageEta p)^2) := by
    apply Rapid.eta.smaller
    filter_upwards [tendsto_stageEta_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with p hp
    exact ⟨sq_nonneg _,by nlinarith [stageEta_pos p]⟩
  have hu0 (p) : 0 ≤ U p := by unfold U S; positivity
  have h1 := hr.linear hr0 _ hu
  have h2 := h1.linear (fun p => mul_nonneg (hu0 p) (hr0 p)) _ hu
  have h3 := h2.linear (fun p => by have := hu0 p; have := hr0 p; positivity) _ hu
  have h4 := h3.linear (fun p => by have := hu0 p; have := hr0 p; positivity) _ hu
  have h := hr.add (((hd.scale 2).add (h4.scale 2)).add (Rapid.eta.scale (6*K^2)))
  have heq (p) : ((params k σ p).T:ℝ) + (params k σ p).R = S p := by
    simp [S,FiniteRule.stageS,(grid_cast k σ hk hs p).1,(grid_cast k σ hk hs p).2]
  unfold budgetQ
  dsimp only
  push_cast
  simp only [heq,capQ_cast,etaQ_cast,params_B,U,K,D,sq,mul_assoc] at h ⊢
  exact h

/-- Finite precision test for simultaneous coverage of all optimal pairs. -/
def coverAt (k σ ε : ℚ) (p : ℕ) : Option (List Answer) :=
  if 1 ≤ p ∧ budgetQ k σ p < ε then some (policyList k σ p) else none

theorem coverAt_eventually {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ) (he : 0 < ε) :
    ∀ᶠ p in atTop, coverAt k σ ε p = some (policyList k σ p) := by
  have h : Tendsto (fun p => (budgetQ k σ p : ℝ)) atTop (𝓝 0) := by
    simpa using rapid_budgetQ hk hs 0
  filter_upwards [eventually_ge_atTop 1, h.eventually (gt_mem_nhds
    ((Rat.cast_pos (K := ℝ)).mpr he))] with p hp hε
  exact ite_eq_left ⟨hp,Rat.cast_lt.mp hε⟩

theorem coverAt_sound {k σ ε : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} {l : List Answer} (h : coverAt k σ ε p = some l) :
    (∀ A ∈ l, controlAdmissible σ (A.first σ) A.second ∧
      controlCost k σ (A.first σ) A.second ≤ controlMinCost k σ + (2:ℝ)^(-(p:ℤ))) ∧
    ∀ a b, controlAdmissible σ a b → controlCost k σ a b = controlMinCost k σ →
      ∃ A ∈ l, jointError σ (A.first σ) A.second a b < ε := by
  unfold coverAt at h
  split at h
  next ht =>
    obtain rfl := Option.some.inj h
    refine ⟨fun A hA => (policyList_sound hk hs ht.1 hA).2,?_⟩
    intro a b ha ho
    obtain ⟨s,_,hp⟩ := certified_path hk hs ha ho
    obtain ⟨hmem,hb⟩ := hp p ht.1
    exact ⟨_,hmem,hb.trans_lt ((budgetQ_spec hk hs p).trans_lt (Rat.cast_lt.mpr ht.2))⟩
  next => contradiction

end Witsenhausen.Numeric
