module

public import Witsenhausen.CorrectionSplit

@[expose] public section

/-!
# Assembly of the interaction estimates

The binary contribution uses the certified midpoint sums and the common
shift. The other tables are compared only with their respective portions
of the density. In particular the allowance for the binary rounding error
is used once across the whole chain.
-/

open MeasureTheory ProbabilityTheory Real Filter
namespace Witsenhausen.ChainCertificate
noncomputable section

private theorem binary_integrable (r : ℝ) (s : ℕ → ℝ) (i : ℕ) :
    Integrable (fun y => coeff (likelihood (weight r) s y i) 0
      (likelihood (weight r) s y (i+1)) * gap s i ^ 2) := by
  have hw (j) : 0 < weight r j := exp_pos _
  have h := (binaryDensity_integrable (hw i) (hw (i+1)) (gap s i)).comp_add_left (-s i)
  refine h.congr (Eventually.of_forall fun y => ?_)
  dsimp only [binaryDensity,likelihood,gap]
  rw [show -s i + y - (s (i+1) - s i) = y - s (i+1) by ring,
    show -s i+y = y-s i by ring]

theorem binaryTotal_integral (r : ℝ) (s : ℕ → ℝ) :
    (∫ y, binaryTotal r s y) =
      ∑ i ∈ Finset.range 18, binaryLoss (weight r i) (weight r (i+1)) (gap s i) := by
  unfold binaryTotal
  rw [integral_finsetSum _ (fun i _ => binary_integrable r s i)]
  exact Finset.sum_congr rfl fun i _ => (binaryLoss_eq_link (weight r) s i).symm

private theorem components_nonnegative (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) (y : ℝ) :
    0 ≤ binaryTotal r s y ∧ 0 ≤ tripleDensity r s y ∧ 0 ≤ mixedDensity r s y := by
  let w := likelihood (weight r) s y
  let I := Finset.range 19
  have hw (i) : 0 ≤ w i := mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  have hm (i) : 0 ≤ mass I w i := by unfold mass; split; exact hw _; exact le_rfl
  have hp (i) : 0 ≤ previous I w i := by unfold previous; split; exact le_rfl; exact hm _
  have hgap (i) : 0 ≤ gap s i := sub_nonneg.mpr (hs (Nat.le_succ _))
  refine ⟨Finset.sum_nonneg fun i _ => ?_, Finset.sum_nonneg fun i _ => ?_,
    Finset.sum_nonneg fun i _ => ?_⟩
  · change 0 ≤ coeff (w i) 0 (w (i+1)) * gap s i ^ 2
    have := hw i
    have := hw (i+1)
    unfold coeff
    positivity
  · change 0 ≤ triplePart I w s i
    have := hm i
    have := hm (i+1)
    have := hm (i+2)
    have := hp i
    have := hgap (i-1)
    have := hgap i
    dsimp only [triplePart,increment,coeff]
    positivity
  · exact mul_nonneg (mixed_nonneg (hm _) (hm _) (hp _) (hm _)) (sq_nonneg _)

private theorem triple_measurable (r : ℝ) (s : ℕ → ℝ) : Measurable (tripleDensity r s) := by
  let I := Finset.range 19
  let w := weight r
  have hl (k : ℕ) : Measurable (fun y => likelihood w s y k) :=
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp
      (measurable_id.sub measurable_const))
  have hm (k : ℕ) : Measurable (fun y => mass I (likelihood w s y) k) := by
    unfold mass
    by_cases h : k ∈ I
    · simpa [h] using hl k
    · simp [h]
  have hp (k : ℕ) : Measurable (fun y => previous I (likelihood w s y) k) := by
    unfold previous
    by_cases h : k = 0
    · simp [h]
    · simpa [h] using hm (k-1)
  unfold tripleDensity
  refine Finset.measurable_sum _ fun k _ => ?_
  change Measurable (fun y => triplePart I (likelihood w s y) s k)
  have hA := hm k
  have hB := hm (k+1)
  have hR := hm (k+2)
  have hU := hp k
  simp only [triplePart,increment,coeff]
  fun_prop

theorem integral_split (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) :
    (∫ y, fourDensity (Finset.range 19) (weight r) s 18 y) =
      (∫ y, binaryTotal r s y) + (∫ y, tripleDensity r s y) + ∫ y, mixedDensity r s y := by
  have hi := (integrated (Finset.range 19) (weight r) s 18 (fun _ => 0)
    ⟨0, by simp⟩ (fun _ _ => exp_pos _) hs (fun _ _ => integrable_const _)).1
  have hb : Integrable (binaryTotal r s) := integrable_finsetSum _ (fun i _ => binary_integrable r s i)
  have ht : Integrable (tripleDensity r s) := by
    apply hi.mono' (triple_measurable r s).aestronglyMeasurable
    filter_upwards with y
    obtain ⟨h1,h2,h3⟩ := components_nonnegative r hs y
    rw [norm_of_nonneg h2,four_split]
    linarith
  have hm : Integrable (mixedDensity r s) := by
    refine (hi.sub (hb.add ht)).congr (Eventually.of_forall fun y => ?_)
    simp [four_split]
  simp_rw [four_split]
  have hbt : Integrable (fun y => binaryTotal r s y + tripleDensity r s y) := hb.add ht
  rw [integral_add hbt hm,integral_add hb ht]

def tripleInteractions (T : DP.Tables) (a : ℕ → DP.Symbol) :=
  ((∑ i ∈ Finset.range 18, DP.triple T (i+1)
    (DP.spacing (DP.prev a i) (a i)) (DP.spacing (a i) (a (i+1))) : ℕ):ℝ) / 10^12

def mixedInteractions (T : DP.Tables) (a : ℕ → DP.Symbol) :=
  ((∑ i ∈ Finset.range 18, DP.four T (i+1)
    (DP.spacing (DP.prev a i) (a i)) (DP.spacing (a i) (a (i+1)))
    (DP.bucket (DP.spacing (a (i+1)) (a (i+2)))) : ℕ):ℝ) / 10^12

theorem interactions_split (T : DP.Tables) (a : ℕ → DP.Symbol) :
    interactions T a =
      binaryInteractions T a + tripleInteractions T a + mixedInteractions T a := by
  unfold interactions binaryInteractions tripleInteractions mixedInteractions
  simp only [DP.interaction,Finset.sum_add_distrib,Nat.cast_add,add_div]

theorem tripleInteractions_int (T : DP.Tables) (s : ℕ → ℝ) :
    Integrable (fun z => tripleInteractions T (code s z)) phase := by
  refine table_integrable (by norm_num : (0:ℝ) < 1/80) (displacements s) (tripleInteractions T) ?_
  intro a b hab
  unfold tripleInteractions
  apply congrArg (fun n : ℕ => (n:ℝ)/10^12)
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have he : DP.prev a i = DP.prev b i := by
    cases i with
    | zero => rfl
    | succ j => exact hab _ (by omega)
  rw [he,hab i (by omega),hab (i+1) (by omega)]

theorem mixedInteractions_int (T : DP.Tables) (s : ℕ → ℝ) :
    Integrable (fun z => mixedInteractions T (code s z)) phase := by
  refine ((interactions_int T s).sub ((binaryInteractions_int T s).add
    (tripleInteractions_int T s))).congr (Eventually.of_forall fun z => ?_)
  simp [interactions_split]

def TripleBound (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ s : ℕ → ℝ, Monotone s →
    (∫ z, tripleInteractions T (code s z) ∂phase) ≤ ∫ y, tripleDensity r s y

def MixedBound (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ s : ℕ → ℝ, Monotone s → ∀ z ∈ Set.Ico (0:ℝ) 1,
    mixedInteractions T (code s z) ≤ ∫ y, mixedDensity r s y

theorem interaction_of_components {r : ℝ} {T : DP.Tables} (hb : BinaryBound r T)
    (ht : TripleBound r T) (hm : MixedBound r T) : InteractionBound r T := by
  intro s hs
  have hmi : (∫ z, mixedInteractions T (code s z) ∂phase) ≤ ∫ y, mixedDensity r s y := by
    have h := integral_mono_ae (mixedInteractions_int T s)
      (integrable_const (∫ y, mixedDensity r s y))
      ((ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0:ℝ)) (b := 1))).mono (hm s hs))
    simpa using h
  have hbt : Integrable (fun z => binaryInteractions T (code s z) +
      tripleInteractions T (code s z)) phase :=
    (binaryInteractions_int T s).add (tripleInteractions_int T s)
  simp_rw [interactions_split]
  rw [integral_add hbt (mixedInteractions_int _ _),
    integral_add (binaryInteractions_int _ _) (tripleInteractions_int _ _),
    integral_split r hs,binaryTotal_integral]
  linarith only [binaryInteractions_bound hb hs,ht s hs,hmi]

end
end Witsenhausen.ChainCertificate
