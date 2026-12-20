module

public import Witsenhausen.IntegerEvaluation
public import Witsenhausen.FirstControl
public import Witsenhausen.ExecutableSolution

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

/-- Existence, precision, absolute convergence and attainment for positive real parameters. -/
theorem exact_cost_and_attainment {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    ∃ (v : ℕ → ℚ) (a b : ℕ → ℝ → ℝ),
    -- (A) Rational cost approximation within 2^{-p}
    (∀ p, 1 ≤ p → |(v p : ℝ) - controlMinCost k σ| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧
    -- (B) Exact minimum expected cost as an absolutely convergent series
    Summable (fun p : ℕ => |(v (p + 2) : ℝ) - (v (p + 1) : ℝ)|) ∧
    (v 1 : ℝ) + ∑' p : ℕ, ((v (p + 2) : ℝ) - (v (p + 1) : ℝ)) =
      controlMinCost k σ ∧
    -- (C) Concrete near-optimal control strategies at every precision p ≥ 1
    (∀ p, 1 ≤ p →
      controlAdmissible σ (a p) (b p) ∧
      controlCost k σ (a p) (b p) ≤
        controlMinCost k σ + (2 : ℝ) ^ (-(p : ℤ))) ∧
    -- (D) Exact optimal control strategies (u₁*, u₂*) as limits of (u₁_seq, u₂_seq)
    (∃ u₁Star u₂Star : ℝ → ℝ,
      controlAdmissible σ u₁Star u₂Star ∧
      controlCost k σ u₁Star u₂Star = controlMinCost k σ ∧
      ({ x : ℝ | ¬ Filter.Tendsto (fun p => a p x) Filter.atTop (nhds (u₁Star x)) }).Countable ∧
      TendstoLocallyUniformly (b) u₂Star Filter.atTop ∧
      Filter.Tendsto
        (fun p => ∫ u, (a p (σ * u) - u₁Star (σ * u)) ^ 2 ∂stdGauss)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun p => ∫ q : ℝ × ℝ,
          (b p (σ * q.1 + a p (σ * q.1) + q.2) -
           u₂Star (σ * q.1 + u₁Star (σ * q.1) + q.2)) ^ 2 ∂stdGaussProd)
        Filter.atTop (nhds 0)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := optimal_strategies_and_cost hk hσ
  exact ⟨vRat k σ, u₁_seq k σ, u₂_seq k σ, h₁, h₂, h₃, h₄, h₅⟩

/-- All optimal policies agree almost everywhere with a minimizing coded pair, and conversely. -/
theorem optimal_policy_classification {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (ha : controlAdmissible σ u₁ u₂) :
    controlCost k σ u₁ u₂ = controlMinCost k σ ↔
    ∃ s : ℕ → Bool,
      M_val k σ (BParam σ) (HParam σ) (stringToCode s) = controlMinCost k σ ∧
      (∀ᵐ u ∂stdGauss, σ*u + u₁ (σ*u) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) (σ*u)) ∧
      (∀ᵐ y ∂volume, -u₂ y = g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  rw [all_optimal_controls hk hσ ha]
  apply exists_congr
  intro s
  rw [controlMinCost_eq_JStar, stageTest_optimal_iff hk hσ s]

end Witsenhausen
