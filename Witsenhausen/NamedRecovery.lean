module
public import Witsenhausen.NamedFirst
public import Witsenhausen.NamedCombine
@[expose] public section

/-! Recovery from names for positive real parameters.

The proof of essential uniqueness is used for termination. The numerical
data are rational. The first table uses the standardized source coordinate,
and the second table is indexed by the actual observation.
-/
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

structure Pair where
  m : ℚ
  S : ℚ
  row : Answer
  decoder : SampledDecoder

noncomputable def Pair.first (P : Pair) (σ : ℝ) := clipped P.m P.S σ P.row

variable {k σ : ℝ} {f g : ℚ → ℚ}

def recover (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (ε : ℚ) (he : 0 < ε) : Pair :=
  let m := scaleFloor hk hs hf hg
  let S := coarse g
  let δ := pairTolerance (coarse f) S ε
  let hd : 0 < δ := pairTolerance_pos (coarse_pos f) he
  ⟨m,S,firstTable hk hs hf hg hu (firstTolerance m S δ) (firstTolerance_pos m S hd),
    sample hk hs hf hg hu S (sampleRadius m S δ) (sampleTolerance δ) (sampleTolerance_pos hd)⟩

theorem recover_correct (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) (ε : ℚ) (he : 0 < ε) :
    let P := recover hk hs hf hg hu ε he
    controlAdmissible σ (P.first σ) P.decoder.eval ∧
    controlCost k σ (P.first σ) P.decoder.eval < controlMinCost k σ + ε ∧
    ∀ a b, controlAdmissible σ a b → controlCost k σ a b = controlMinCost k σ →
      jointError σ (P.first σ) P.decoder.eval a b < ε := by
  intro P
  let m := scaleFloor hk hs hf hg
  let S := coarse g
  let δ := pairTolerance (coarse f) S ε
  have hd : 0 < δ := pairTolerance_pos (coarse_pos f) he
  have hK : k ≤ coarse f := by linarith [coarse_bound hf]
  have hS : σ ≤ coarse g := by linarith [coarse_bound hg]
  have w := scale_spec hk hs hf hg
  have hall (a b : ℝ → ℝ) (ha : controlAdmissible σ a b)
      (ho : controlCost k σ a b = controlMinCost k σ) :
      controlAdmissible σ (P.first σ) P.decoder.eval ∧
      jointError σ (P.first σ) P.decoder.eval a b < ε ∧
      controlCost k σ (P.first σ) P.decoder.eval < controlMinCost k σ + ε := by
    have h := firstTable_correct hk hs hf hg hu _ (firstTolerance_pos m S hd) ha ho
    exact combine_clipped hk hs hf hg hu w.1 w.2.1 hK hS he h.1 ha ho h.2
  obtain ⟨a,b,ha,ho,_⟩ := (optimal_strategies_and_cost hk hs).2.2.2.2.1
  exact ⟨(hall a b ha ho).1,(hall a b ha ho).2.2,fun x y hx hy => (hall x y hx hy).2.1⟩

def Pair.eval (P : Pair) (g : ℚ → ℚ) (u y ε : ℚ) : ℚ × ℚ :=
  let x := g (ε/(3*(|u|+1))) * u
  let C := 2*|x| + controlCap P.m P.S
  (max (-C) (min C (u + P.row.firstControl 1 u)) - x, P.decoder.evalRat y)

private theorem clip_diff {x y : ℝ} (z c : ℝ) :
    |(max (-(2*|x|+c)) (min (2*|x|+c) z)-x) -
      (max (-(2*|y|+c)) (min (2*|y|+c) z)-y)| ≤ 3*|x-y| := by
  have h := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
  have ht := abs_le.mp (le_refl |x-y|)
  rw [abs_le]
  rcases le_total (2*|x|+c) z with h₁|h₁ <;>
    rcases le_total (2*|y|+c) z with h₂|h₂ <;>
    simp only [min_eq_left h₁,min_eq_right h₁,min_eq_left h₂,min_eq_right h₂] <;>
    simp only [max_def] <;> split_ifs <;> constructor <;> linarith

theorem Pair.eval_correct (P : Pair) (hs : 0 < σ) (hg : Names g σ)
    (u y ε : ℚ) (he : 0 < ε) :
    |((P.eval g u y ε).1:ℝ) - P.first σ (σ*u)| < ε ∧
      ((P.eval g u y ε).2:ℝ) = P.decoder.eval y := by
  refine ⟨?_,SampledDecoder.evalRat_eq _ _⟩
  let d := ε/(3*(|u|+1))
  have hd : 0 < d := by unfold d; positivity
  have h : |(g d:ℝ)*u-σ*u| ≤ (d:ℝ)*|u| := by
    rw [← sub_mul,abs_mul,Rat.cast_abs]
    exact mul_le_mul_of_nonneg_right (hg d hd) (abs_nonneg _)
  have h1 : 3*((d:ℝ)*|u|) < ε := by
    have ht := div_mul_cancel₀ ε (by positivity : 3*(|u|+1) ≠ (0:ℚ))
    have hr := congrArg (fun a : ℚ => (a:ℝ)) (show d*(3*(|u|+1)) = ε from ht)
    push_cast at hr
    rw [Rat.cast_abs]
    linarith [(Rat.cast_pos (K := ℝ)).mpr hd]
  unfold Pair.eval Pair.first clipped
  dsimp only
  rw [normalized _ hs]
  unfold state
  push_cast
  rw [Answer.firstControl_cast,Rat.cast_one]
  exact (clip_diff _ _).trans_lt ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans_lt h1)

end Witsenhausen.Numeric.Named
