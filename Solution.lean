module

public import Witsenhausen.IntegerEvaluation
public import Witsenhausen.FirstControl
public import Witsenhausen.ExecutableSolution

/-! The public import of ExecutableSolution exposes the original proofs of
Numeric.solve_correct and Numeric.all_solutions to Comparator. The two
real-parameter corollaries and the evaluation and equation theorems complete the six targets. -/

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

namespace Numeric

/-- Degree sufficient for absolute error below 2^(-d) in the second action. -/
def Answer.evaluationDegree (a : Answer) (y : ℚ) (d : ℕ) : ℕ :=
  let x := (a.H : ℚ) * (1 + |y|)
  let h := halfFloor x
  let C := |derivPoly a.rectangle y| / h^2
  max ⌈6*x⌉₊ (DyadicRounding.precision (min h ((1 / 2^d) / (C+1))))

/-- Evaluate the finite first action exactly and enclose the second at rational inputs.
The width bounds evaluation error for this stage, not its distance to the limiting policy. -/
theorem evaluate_controls (a : Answer) (σ x y : ℚ) (d : ℕ) :
    let z := a.secondControl y (a.evaluationDegree y d)
    (a.firstControl σ x : ℝ) = a.first σ x ∧
    (z.1 : ℝ) ≤ a.second y ∧ a.second y ≤ (z.2 : ℝ) ∧
    z.2 - z.1 < 1 / 2^d := by
  let q := a.evaluationDegree y d
  have h := secondControl_spec a y q
  refine ⟨a.firstControl_cast σ x, h.1, h.2, ?_⟩
  let X := (a.H : ℚ) * (1 + |y|)
  let L := 2 * |y| + a.B
  let D := derivPoly a.rectangle y
  let u := halfFloor X
  let C := |D| / u^2
  let tol := min u ((1 / 2^d) / (C+1))
  have hu : 0 < u := halfFloor_pos X
  have hc : 0 ≤ C := by unfold C; positivity
  have ht : 0 < tol := by unfold tol; positivity
  have hq : max ⌈6*X⌉₊ (DyadicRounding.precision tol) ≤ q := le_rfl
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  have hdeg : 6*X ≤ (↑(2*q+1 : ℕ) : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hx : 0 ≤ X := by unfold X; positivity
  let b := expNegBounds X q
  have hw : b.2 - b.1 < tol := by
    refine (expNegBounds_width X q hx hdeg).trans_lt (lt_of_le_of_lt ?_
      (DyadicRounding.precision_spec ht).1)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hsmall,htarget⟩ := lt_min_iff.mp hw
  have e := expNegBounds_spec X hx q
  have hb : b.1 ≤ b.2 := Rat.cast_le (K := ℝ) |>.mp (e.1.trans e.2)
  have hlow : 2*u ≤ b.2 := by exact_mod_cast (halfFloor_le X).trans e.2
  have hlo : u ≤ b.1 := by linarith
  have hp := hu.trans_le hlo
  have he : decoder a.B a.H a.rectangle y q =
      quotientBounds L (poly a.rectangle y) D b.1 b.2 := by
    change (if 0 < b.1 then quotientBounds L (poly a.rectangle y) D b.1 b.2 else (-L,L)) = _
    exact ite_eq_left hp
  change -(decoder a.B a.H a.rectangle y q).1 - -(decoder a.B a.H a.rectangle y q).2 < _
  rw [neg_sub_neg, he]
  apply le_trans (quotient_width L (poly a.rectangle y) D hp hb) _ |>.trans_lt
  · exact (lt_div_iff₀ (by positivity)).mp htarget
  · rw [mul_comm (b.2-b.1)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hb)
    refine le_trans ?_ (show C ≤ C+1 by linarith)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hu.le hlo 2)

open RationalTables

/-- Defining equations for every implementation whose generated auxiliary names can
depend on module boundaries. Both recursions have base and successor equations.
The rectangle equation fixes every coordinate and the table equation fixes all
three entry functions. -/
theorem construction_equations :
    (∀ b : ℕ → Bool, bitsToReal b =
      -1 + 2 * ∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) ∧
    (∀ B y : ℝ, linearEnvelope B y = 2 * |y| + B) ∧
    (∀ (a : Stage) (s : ℕ → Bool) (j : Fin (a.m+1)),
      (a.rect s j).val = prefixVal a.l (bitAt s j.val)) ∧
    (∀ (test : ℕ → Bool) (i : ℕ), first test i 0 = i) ∧
    (∀ (test : ℕ → Bool) (i n : ℕ),
      first test i (n+1) = if test i then i else first test (i+1) n) ∧
    (∀ (K : Type) [Field K] (x : K), seriesE x 0 = 1) ∧
    (∀ (K : Type) [Field K] (x : K) (n : ℕ),
      seriesE x (n+1) = seriesE x n + (-x)^(n+1) / (n+1).factorial) ∧
    (∀ (K : Type) [Field K] (x : K) (n : ℕ), primitiveE x n =
      ∑ i ∈ Finset.range (n+1), (-1/2:K)^i / i.factorial * x^(2*i+1) / (↑(2*i+1 : ℕ) : K)) ∧
    (∀ (z : Params) (k σ : ℚ),
      let table := adaptiveData z k σ
      (∀ i, table.w i = massEntry z.R i z.d) ∧
      (∀ i j, table.a i j =
        DyadicRounding.lower z.d (k * (mid z.T j - σ * mid z.R i)^2)) ∧
      (∀ r j i, table.h r j i =
        let t := mid z.T j
        let v := mid z.R i
        let q := noiseDegree z.B z.H r t v z.d
        DyadicRounding.lower z.d (noiseLoss z.B z.H r t v q).1)) ∧
    (∀ (a : Answer) (σ x : ℝ), a.first σ x =
      (if x / σ ∈ Set.Icc (-(a.R:ℝ)) (a.R:ℝ) then
        ((a.rows[min ⌊(x/σ + a.R) / (2 * a.R / (a.rows.length:ℝ))⌋₊ (a.rows.length-1)]?.getD 0 : ℚ) : ℝ)
       else 0) - x) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_,
    fun _ _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
  · intros; simp only [first]
  · intros; simp only [first]
  · intros; simp only [seriesE]
  · intros; simp only [seriesE]
  · intro z k σ
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

end Numeric

end Witsenhausen
