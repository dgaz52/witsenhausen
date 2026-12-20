module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Data.Nat.Pairing

/-!
# Optimal strategies and exact costs in Witsenhausen’s counterexample

The input is σ times a standard Gaussian. An independent standard Gaussian
perturbs the observation. The first action is added to the input and the
second to the resulting state. The effort coefficient is k, not its square.

The first theorem gives a rational series and attaining limits of policies.
The second classifies every optimal pair up to the two relevant null sets.
A bit stream encodes a sequence of coefficients in [−1,1]. The decoder is
a clipped logarithmic derivative with a positive denominator floor. For
each input the first state is the least minimizer of conditional loss.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

noncomputable def stdGauss : Measure ℝ := gaussianReal 0 1

noncomputable def stdGaussProd : Measure (ℝ × ℝ) := stdGauss.prod stdGauss

def controlAdmissible (σ : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  Measurable u₁ ∧ Measurable u₂ ∧
  Integrable (fun u => (u₁ (σ * u)) ^ 2) stdGauss ∧
  Integrable (fun p : ℝ × ℝ =>
    (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) stdGaussProd

noncomputable def controlCost (k σ : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (k * (u₁ (σ * p.1)) ^ 2 +
      (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd

noncomputable def controlMinCost (k σ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ u₁ u₂, controlAdmissible σ u₁ u₂ ∧ controlCost k σ u₁ u₂ = c }

noncomputable def BParam (σ : ℝ) : ℕ :=
  Nat.ceil (2 + 2 * σ)

noncomputable def HParam (σ : ℝ) : ℕ :=
  Nat.ceil (2 + 2 * σ + 2 * σ ^ 2)

noncomputable def bitsToReal (b : ℕ → Bool) : ℝ :=
  -1 + 2 * ∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0

def bitAt (s : ℕ → Bool) (j r : ℕ) : Bool :=
  s (Nat.pair j r)

noncomputable def stringToCode (s : ℕ → Bool) (j : ℕ) : ℝ :=
  bitsToReal (bitAt s j)

noncomputable def weightD (j : ℕ) : ℝ :=
  if j = 0 then 1 else (4 / (Nat.ceil (Real.sqrt j) : ℝ)) ^ j

noncomputable def A_c (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' j, weightD j * c j * z ^ j

noncomputable def A_c_deriv (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * z ^ j

noncomputable def denomFloor (H y : ℝ) : ℝ :=
  Real.exp (-H * (1 + |y|))

def clip (L x : ℝ) : ℝ :=
  max (-L) (min L x)

def linearEnvelope (B y : ℝ) : ℝ :=
  2 * |y| + B

noncomputable def clippedDecoder (B H : ℝ) (A A' : ℝ → ℝ) (y : ℝ) : ℝ :=
  clip (linearEnvelope B y) (A' y / max (denomFloor H y) (A y))

noncomputable def g_c (B H : ℝ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  clippedDecoder B H (A_c c) (A_c_deriv c) y

noncomputable def R_c (B H : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∫ v : ℝ, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss

def condLoss (k : ℝ) (R : ℝ → ℝ) (x t : ℝ) : ℝ :=
  k * (t - x) ^ 2 + R t

noncomputable def Q_c (k B H : ℝ) (c : ℕ → ℝ) (x t : ℝ) : ℝ :=
  condLoss k (R_c B H c) x t

noncomputable def m_c (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range (Q_c k B H c x))

noncomputable def M_val (k σ B H : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∫ u : ℝ, m_c k B H c (σ * u) ∂stdGauss

noncomputable def f_min (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t }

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
  sorry

/-- All optimal policies agree almost everywhere with a minimizing coded pair, and conversely. -/
theorem optimal_policy_classification {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (ha : controlAdmissible σ u₁ u₂) :
    controlCost k σ u₁ u₂ = controlMinCost k σ ↔
    ∃ s : ℕ → Bool,
      M_val k σ (BParam σ) (HParam σ) (stringToCode s) = controlMinCost k σ ∧
      (∀ᵐ u ∂stdGauss, σ*u + u₁ (σ*u) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) (σ*u)) ∧
      (∀ᵐ y ∂volume, -u₂ y = g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  sorry

end Witsenhausen
