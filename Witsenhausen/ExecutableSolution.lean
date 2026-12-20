module

public import Witsenhausen.TableTransfer
public import Witsenhausen.ScheduleTransfer
public import Witsenhausen.Fallback
public import Witsenhausen.AllOptimalControls
public import Witsenhausen.ConcreteSearchBound

@[expose] public section


open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open FiniteRule

@[instance_reducible] noncomputable def chosenFamily (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :=
  specialize k σ (certified k σ hk hs)

theorem tables_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    @tables (chosenFamily k σ hk hs) k σ = adaptiveStage k σ := by
  funext p
  unfold tables chosenFamily
  rw [specialize_pick]
  rfl

theorem solve_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    solve k σ p = @result (chosenFamily k σ hk hs) k σ p := by
  unfold result
  rw [tables_eq, ← params_B k σ p, ← params_H k σ p]
  unfold FiniteRule.stageR FiniteRule.stageT chosenFamily
  rw [specialize_pick]
  rfl

theorem solve_correct (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    (∀ p, 1 ≤ p → |((solve k σ p).cost : ℝ) - controlMinCost k σ| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧

    Summable (fun p : ℕ => |((solve k σ (p+2)).cost : ℝ) - ((solve k σ (p+1)).cost : ℝ)|) ∧
    ((solve k σ 1).cost : ℝ) + ∑' p : ℕ, (((solve k σ (p+2)).cost : ℝ) - ((solve k σ (p+1)).cost : ℝ)) =
      controlMinCost k σ ∧

    (∀ p, 1 ≤ p →
      controlAdmissible σ ((solve k σ p).first σ) ((solve k σ p).second) ∧
      controlCost k σ ((solve k σ p).first σ) ((solve k σ p).second) ≤
        controlMinCost k σ + (2 : ℝ) ^ (-(p : ℤ))) ∧

    (∃ u₁Star u₂Star : ℝ → ℝ,
      controlAdmissible σ u₁Star u₂Star ∧
      controlCost k σ u₁Star u₂Star = controlMinCost k σ ∧
      ({ x : ℝ | ¬ Filter.Tendsto (fun p => (solve k σ p).first σ x) Filter.atTop (nhds (u₁Star x)) }).Countable ∧
      TendstoLocallyUniformly ((fun p => (solve k σ p).second)) u₂Star Filter.atTop ∧
      Filter.Tendsto
        (fun p => ∫ u, ((solve k σ p).first σ ((σ:ℝ) * u) - u₁Star ((σ:ℝ) * u)) ^ 2 ∂stdGauss)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun p => ∫ q : ℝ × ℝ,
          ((solve k σ p).second ((σ:ℝ) * q.1 + (solve k σ p).first σ ((σ:ℝ) * q.1) + q.2) -
           u₂Star ((σ:ℝ) * q.1 + u₁Star ((σ:ℝ) * q.1) + q.2)) ^ 2 ∂stdGaussProd)
        Filter.atTop (nhds 0)) ∧

    (∀ s : ℕ → Bool,
      M_val k σ (BParam σ) (HParam σ) (stringToCode s) = controlMinCost k σ ↔
      ∀ p, RationalTables.passes (adaptiveStage k σ) p s = true) := by
  let _ : Family := chosenFamily k σ hk hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs' : (0:ℝ) < σ := by exact_mod_cast hs
  have cost (p : ℕ) (hp : 1 ≤ p) : (solve k σ p).cost = FiniteRule.vRat k σ p := by
    rw [solve_eq k σ hk hs]
    exact values k σ p hp
  have u₁ : (fun p => (solve k σ p).first σ) = FiniteRule.u₁_seq k σ := by
    funext p
    rw [solve_eq k σ hk hs]
    exact first_eq hk' hs' p
  have u₂ : (fun p => (solve k σ p).second) = FiniteRule.u₂_seq k σ := by
    funext p
    rw [solve_eq k σ hk hs]
    exact second_eq hk' hs' p
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := FiniteRule.optimal_strategies_and_cost hk' hs'
  refine ⟨fun p hp => ?_, ?_, ?_, ?_, ?_, fun s => ?_⟩
  · rw [cost p hp]; exact ha p hp
  · simpa only [cost _ (Nat.succ_pos _)] using hb
  · simpa only [cost _ (Nat.succ_pos _)] using hc
  · rw [← u₁, ← u₂] at hd
    exact hd
  · rw [← u₁, ← u₂] at he
    exact he
  · rw [hf, ← tables_eq k σ hk hs]
    exact forall_congr' fun p => (tests k σ p s).symm


theorem all_solutions (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (ha : controlAdmissible σ u₁ u₂) :
    controlCost k σ u₁ u₂ = controlMinCost k σ ↔
    ∃ s : ℕ → Bool, (∀ p, RationalTables.passes (adaptiveStage k σ) p s = true) ∧
      (∀ᵐ u ∂stdGauss, (σ:ℝ)*u + u₁ ((σ:ℝ)*u) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) ((σ:ℝ)*u)) ∧
      (∀ᵐ y ∂volume, -u₂ y = g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  have hk' := (Rat.cast_pos (K := ℝ)).mpr hk
  have hs' := (Rat.cast_pos (K := ℝ)).mpr hs
  rw [all_optimal_controls hk' hs' ha]
  apply exists_congr
  intro s
  apply and_congr_left'
  rw [← (solve_correct k σ hk hs).2.2.2.2.2 s, controlMinCost_eq_JStar]
  exact (Witsenhausen.stageTest_optimal_iff hk' hs' s).symm

end Witsenhausen.Numeric
