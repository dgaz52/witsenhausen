module

public import Witsenhausen.JointRecovery
public import Witsenhausen.MassPrecision

@[expose] public section

/-!
# Certified distances between first controls on a common finite grid

The additive terms cancel pointwise. The squared difference is constant
on each source cell and vanishes outside the grid. A precision adjustment
depending on the sum of the squared row differences keeps the final
absolute error below the requested dyadic tolerance.
-/

open MeasureTheory ProbabilityTheory Filter
namespace Witsenhausen.Numeric

def rowGap (a b : Answer) (i : Fin a.rows.length) : ℚ :=
  (a.rows[i.val]?.getD 0 - b.rows[i.val]?.getD 0)^2

def firstDistance (a b : Answer) (d : ℕ) : ℚ :=
  let m := d + depth (∑ i, rowGap a b i)
  ∑ i, massEntry a.R i m * rowGap a b i

noncomputable def firstMSE (σ : ℝ) (a b : Answer) : ℝ :=
  ∫ u, (a.first σ (σ*u) - b.first σ (σ*u))^2 ∂stdGauss

private theorem distance_mass_eq (R : ℕ) {n : ℕ} (i : Fin n) :
    stdGauss.real (Set.Ioc ((mid R i - R / (n:ℚ) : ℚ):ℝ)
      ((mid R i + R / (n:ℚ) : ℚ):ℝ)) = (stdGauss (cellSet R n i)).toReal := by
  have hl : ((mid R i - R / (n:ℚ) : ℚ):ℝ) = cellLeft R n i := by
    unfold mid cellLeft; push_cast; ring
  have hr : ((mid R i + R / (n:ℚ) : ℚ):ℝ) = cellRight R n i := by
    unfold mid cellRight; push_cast; ring
  rw [hl, hr]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hac : stdGauss ≪ volume := gaussianReal_absolutelyContinuous _ one_ne_zero
  apply hac.ae_le
  have ne (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [ne (cellLeft R n i),
    ne (cellRight R n i)] with x hx hy
  simp only [Set.mem_Ioc, cellSet]
  split
  · simp only [Set.mem_Ico]
    exact ⟨fun h => ⟨h.1.le, lt_of_le_of_ne h.2 hy⟩,
      fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2.le⟩⟩
  · rename_i h
    rw [cellRight_last_eq_L R n i h]
    simp only [Set.mem_Icc]
    exact ⟨fun u => ⟨u.1.le, u.2⟩,
      fun u => ⟨lt_of_le_of_ne u.1 (Ne.symm hx), u.2⟩⟩

theorem firstMSE_eq_sum {σ : ℝ} (hs : 0 < σ) {a b : Answer}
    (hr : 0 < a.R) (hn : 0 < a.rows.length)
    (he : b.R = a.R) (hl : b.rows.length = a.rows.length) :
    firstMSE σ a b = ∑ i, (stdGauss (cellSet a.R a.rows.length i)).toReal *
      (rowGap a b i : ℝ) := by
  have hR : (0:ℝ) < a.R := by exact_mod_cast hr
  let C := cellSet a.R a.rows.length
  let q := fun i => (rowGap a b i : ℝ)
  have hm (i) : MeasurableSet (C i) := measurableSet_cellSet _ _ _
  have hf : (fun u => (a.first σ (σ*u) - b.first σ (σ*u))^2) =
      fun u => ∑ i, (C i).indicator (fun _ => q i) u := by
    funext u
    unfold Answer.first
    rw [he,hl,mul_div_cancel_left₀ _ hs.ne',sub_sub_sub_cancel_right]
    by_cases hu : u ∈ Set.Icc (-(a.R:ℝ)) (a.R:ℝ)
    · let j := cellIdx a.R a.rows.length hn u
      have hj : u ∈ C j := mem_cellSet_cellIdx hR _ hn hu
      rw [ite_eq_left hu,ite_eq_left hu, Finset.sum_eq_single j, Set.indicator_of_mem hj]
      · unfold q rowGap
        push_cast
        rfl
      · intro i _ hi
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_cellSet hR.le _ (Ne.symm hi)) hj) _
      · simp
    · rw [ite_eq_right hu,ite_eq_right hu]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow]
      symm
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem ?_ _
      exact fun h => hu (cellSet_subset_Icc hR.le _ i h)
  unfold firstMSE
  rw [hf,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hm i), setIntegral_const,smul_eq_mul]
    rfl
  · intro i _
    exact (integrable_const _).indicator (hm i)

theorem firstDistance_spec {σ : ℝ} (hs : 0 < σ) {a b : Answer}
    (hr : 0 < a.R) (hn : 0 < a.rows.length)
    (he : b.R = a.R) (hl : b.rows.length = a.rows.length) (d : ℕ) :
    Accurate (firstMSE σ a b) (firstDistance a b d) d := by
  let h := depth (∑ i, rowGap a b i)
  let m := d+h
  let q := fun i => (rowGap a b i : ℝ)
  let w := fun i : Fin a.rows.length => (massEntry a.R i m : ℝ)
  let M := fun i => (stdGauss (cellSet a.R a.rows.length i)).toReal
  have hw (i : Fin a.rows.length) : 0 ≤ w i ∧ w i ≤ M i ∧ M i - w i < 2 / 2^m := by
    have hi := massEntry_spec a.R i m
    dsimp only at hi
    rw [distance_mass_eq] at hi
    exact hi
  have hq (i) : 0 ≤ q i := by unfold q rowGap; positivity
  have hd : ∑ i, q i < (2:ℝ)^h := by
    have h' : ∑ i, rowGap a b i < (2:ℚ)^h := (depth_spec _ _).mp le_rfl
    unfold q
    exact_mod_cast h'
  rw [firstMSE_eq_sum hs hr hn he hl]
  unfold Accurate firstDistance
  push_cast
  change 0 ≤ ∑ i, w i*q i ∧ (∑ i, w i*q i) ≤ ∑ i, M i*q i ∧
    (∑ i, M i*q i) - (∑ i, w i*q i) < 2/2^d
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).1 (hq i)),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i).2.1 (hq i)), ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, 2 / (2:ℝ)^m * q i := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (hw i).2.2.le (hq i)
    _ = 2/(2:ℝ)^m * ∑ i, q i := (Finset.mul_sum ..).symm
    _ < 2/(2:ℝ)^m * 2^h := mul_lt_mul_of_pos_left hd (by positivity)
    _ = _ := by unfold m; rw [pow_add]; field_simp

theorem policyList_firstDistance {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} {a b : Answer} (ha : a ∈ policyList k σ p) (hb : b ∈ policyList k σ p)
    (d : ℕ) : Accurate (firstMSE σ a b) (firstDistance a b d) d := by
  obtain ⟨s,_,rfl⟩ := (mem_policyList k σ p a).mp ha
  obtain ⟨t,_,rfl⟩ := (mem_policyList k σ p b).mp hb
  apply firstDistance_spec (by exact_mod_cast hs)
  · exact lt_of_lt_of_le (by decide : 0 < 2) (radius_transfer k σ hk hs p).1
  · simp only [pathPolicy,packPolicy,List.length_ofFn]
    change 0 < max 1 (params k σ p).nu
    omega
  · rfl
  · simp only [pathPolicy,packPolicy,List.length_ofFn]

def maxDistanceOn {α : Type} (f : α → ℚ) : List α → ℚ
  | [] => 0
  | a :: l => max (f a) (maxDistanceOn f l)

private theorem maxDistanceOn_le {α : Type} (f : α → ℚ) (l : List α) (r : ℝ) :
    (maxDistanceOn f l : ℝ) ≤ r ↔ 0 ≤ r ∧ ∀ a ∈ l, (f a : ℝ) ≤ r := by
  induction l with
  | nil => simp [maxDistanceOn]
  | cons a l ih =>
    simp only [maxDistanceOn,Rat.cast_max,max_le_iff,ih,List.forall_mem_cons]
    exact and_left_comm

/-- Rational lower approximation to the squared diameter of the first actions. -/
def firstDiameter (k σ : ℚ) (p d : ℕ) : ℚ :=
  let l := policyList k σ p
  maxDistanceOn (fun ab => firstDistance ab.1 ab.2 d) (l.product l)

/-- The computed lower endpoint is below every nonnegative upper bound
for all squared distances. Adding the dyadic tolerance bounds every pair. -/
theorem firstDiameter_spec {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ) (p d : ℕ) :
    let l := policyList k σ p
    let D := (firstDiameter k σ p d : ℝ)
    (∀ r : ℝ, 0 ≤ r → (∀ a ∈ l, ∀ b ∈ l, firstMSE σ a b ≤ r) → D ≤ r) ∧
      ∀ a ∈ l, ∀ b ∈ l, firstMSE σ a b < D + 2 / 2^d := by
  intro l D
  have eq (r : ℝ) : D ≤ r ↔ 0 ≤ r ∧
      ∀ ab ∈ l.product l, (firstDistance ab.1 ab.2 d : ℝ) ≤ r :=
    maxDistanceOn_le (fun ab : Answer × Answer => firstDistance ab.1 ab.2 d) (l.product l) r
  constructor
  · intro r hr h
    refine (eq r).mpr ⟨hr,?_⟩
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := List.mem_product.mp hab
    exact (policyList_firstDistance hk hs ha hb d).2.1.trans (h a ha b hb)
  · intro a ha b hb
    have h : (firstDistance a b d : ℝ) ≤ D :=
      ((eq D).mp le_rfl).2 (a,b) (List.mem_product.mpr ⟨ha,hb⟩)
    linarith [(policyList_firstDistance hk hs ha hb d).2.2]

end Witsenhausen.Numeric
