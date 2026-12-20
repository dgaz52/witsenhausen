module
public import Witsenhausen.MixedCells
public import Witsenhausen.InteractionSplit

@[expose] public section

/-!
# Four-point table verification

The eight bins give upper bounds on the two neighboring rounded gaps.
Only regular vertices can produce a nonzero contribution. The 240 cells
are shifted to the true midpoint before comparison with the density.
-/

open MeasureTheory ProbabilityTheory Filter Real
namespace Witsenhausen.ChainCertificate
noncomputable section

def binEnd (p : DP.Bin) : ℤ :=
  if p = 0 then 7 else if p = 1 then 10 else if p = 2 then 13 else
  if p = 3 then 16 else if p = 4 then 20 else if p = 5 then 27 else
  if p = 6 then 40 else 72

theorem binEnd_spec {g : ℤ} {p : DP.Bin} (h : DP.bucket g = some p) :
    g ≤ binEnd p ∧ binEnd p ≤ 72 := by
  unfold DP.bucket at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst p; norm_num [binEnd]; assumption

def scaledSpacing (s : ℕ → ℝ) (z : ℝ) (i : ℕ) :=
  DP.spacing (code s z i) (code s z (i+1))

theorem spacing_error (s : ℕ → ℝ) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (i : ℕ) (hi : scaledSpacing s z i ≤ 720) :
    |(scaledSpacing s z i:ℝ)/80 - gap s i| < 1/80 := by
  have hh : DP.spacing (code s z i) (code s z (i+1)) ≤ 720 := hi
  unfold DP.spacing at hh
  split at hh
  · omega
  next hn =>
    have he := (gap_law (show (0:ℝ)<1/80 by norm_num) 203
      (displacements s i) (displacements s (i+1))).error z hz
    rw [regular_gap _ _ _ _ (not_or.mp hn).1 (not_or.mp hn).2] at he
    have hx : (scaledSpacing s z i:ℝ)/80 = (1/80) *
        (203 + ((code s z (i+1)).val:ℝ) - (code s z i).val) := by
      unfold scaledSpacing DP.spacing
      rw [ite_eq_right hn]
      push_cast
      ring
    have hy : (↑(203:ℕ):ℝ)*(1/80)+displacements s (i+1)-displacements s i = gap s i := by
      unfold gap displacements source
      push_cast
      ring
    rw [hx,← hy]
    exact he

theorem bucket_gap (s : ℕ → ℝ) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    {i : ℕ} {p : DP.Bin} (hp : DP.bucket (scaledSpacing s z i) = some p) :
    gap s i ≤ (binEnd p:ℝ)/80+1/80 := by
  obtain ⟨ha,hb⟩ := binEnd_spec hp
  have h := spacing_error s hz i (by omega)
  have h' : (scaledSpacing s z i:ℝ) ≤ binEnd p := by exact_mod_cast ha
  rw [abs_lt] at h
  linarith

private theorem mixed_le {A B U V : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : 0 ≤ U) (hv : 0 ≤ V) : mixed A B U V ≤ A+U := by
  have he := correction_identity ha hb hu hv
  have h : coeff (A+U) 0 (B+V) ≤ A+U := by
    unfold coeff
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 : 0 ≤ coeff A 0 B := by unfold coeff; positivity
  have h2 : 0 ≤ U*B^2/((A+B)*(A+B+U)) := by positivity
  have h3 : 0 ≤ V*A^2/((A+B)*(A+B+V)) := by positivity
  unfold mixed mixedNumerator mixedDenominator
  linarith only [he,h,h1,h2,h3]

def mixedLink (r : ℝ) (s : ℕ → ℝ) (i : ℕ) (y : ℝ) :=
  mixedPart (Finset.range 19) (likelihood (weight r) s y) s i

theorem mixedLink_nonneg (r : ℝ) (s : ℕ → ℝ) (i : ℕ) (y : ℝ) :
    0 ≤ mixedLink r s i y := by
  have hm (j) : 0 ≤ mass (Finset.range 19) (likelihood (weight r) s y) j := by
    unfold mass
    split
    · exact mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
    · exact le_rfl
  have hp : 0 ≤ previous (Finset.range 19) (likelihood (weight r) s y) i := by
    unfold previous; split; exact le_rfl; exact hm _
  exact mul_nonneg (mixed_nonneg (hm _) (hm _) hp (hm _)) (sq_nonneg _)

private theorem link_eq (r : ℝ) (s : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ 16) (y : ℝ) :
    mixedLink r s i y =
    mixed (likelihood (weight r) s y i) (likelihood (weight r) s y (i+1))
      (likelihood (weight r) s y (i-1)) (likelihood (weight r) s y (i+2)) * gap s i^2 := by
  simp [mixedLink,mixedPart,previous,mass,Finset.mem_range,show i ≠ 0 by omega,
    show i < 19 by omega,show i+1 < 19 by omega,show i-1 < 19 by omega,show i+2 < 19 by omega]

theorem mixedLink_integrable (r : ℝ) (s : ℕ → ℝ) {i : ℕ} (hi : i < 18) :
    Integrable (mixedLink r s i) := by
  by_cases h : 1 ≤ i ∧ i ≤ 16
  · let w := weight r
    have hL (j : ℕ) : Integrable (fun y => likelihood w s y j) := by
      have h := ((integrable_gaussianPDFReal 0 1).comp_add_left (-s j)).const_mul (w j)
      simpa only [likelihood,sub_eq_neg_add] using h
    have hm (j : ℕ) : Measurable (fun y => likelihood w s y j) :=
      measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp
        (measurable_id.sub measurable_const))
    refine (((hL i).add (hL (i-1))).mul_const (gap s i^2)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have he : mixedLink r s i = fun y => mixed (likelihood w s y i)
          (likelihood w s y (i+1)) (likelihood w s y (i-1))
          (likelihood w s y (i+2)) * gap s i^2 := funext (link_eq r s h.1 h.2)
      rw [he]
      have := hm i
      have := hm (i+1)
      have := hm (i-1)
      have := hm (i+2)
      unfold mixed mixedNumerator mixedDenominator
      fun_prop
    · filter_upwards with y
      rw [norm_of_nonneg (mixedLink_nonneg _ _ _ _),link_eq r s h.1 h.2]
      have hw (j : ℕ) : 0 < likelihood w s y j :=
        mul_pos (exp_pos _) (gaussianPDFReal_pos _ _ _ one_ne_zero)
      exact mul_le_mul_of_nonneg_right (mixed_le (hw _) (hw _) (hw _).le (hw _).le)
        (sq_nonneg _)
  · have he : mixedLink r s i = fun _ => 0 := by
      funext y
      rcases show i = 0 ∨ i = 17 by omega with rfl|rfl <;>
        simp [mixedLink,mixedPart,previous,mixed,mixedNumerator,mass]
    rw [he]
    exact integrable_zero _ _ _

def mixedTable (r : ℝ) (i j : ℕ) (p q : DP.Bin) :=
  mixedSum (weight r i) (weight r (i+1)) (weight r (i-1)) (weight r (i+2))
    (j/80) (binEnd p/80) (binEnd q/80)

theorem mixedTable_le (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i ≤ 16) (hx : 320 ≤ j) (p q : DP.Bin)
    (ht : |(j:ℝ)/80-gap s i| ≤ 1/80)
    (hg : gap s (i-1) ≤ (binEnd p:ℝ)/80 + 1/80)
    (hf : gap s (i+1) ≤ (binEnd q:ℝ)/80 + 1/80) :
    mixedTable r i j p q ≤ ∫ y, mixedLink r s i y := by
  let c := (s i+s (i+1))/2
  apply sum_cells (mixedLink_integrable r s (show i < 18 by omega)) (mixedLink_nonneg r s i) c
  intro m hm y hy
  have hw (j) : 0 < weight r j := exp_pos _
  have hh (j) : 0 ≤ gap s j := sub_nonneg.mpr (hs (Nat.le_succ _))
  have hx' : (320:ℝ) ≤ j := by exact_mod_cast hx
  have h := mixedCell_le (hw i) (hw (i+1)) (hw (i-1)) (hw (i+2)) (by linarith : 4 ≤ (j:ℝ)/80)
    ht (hh _) (hh _) hg hf hm hy
  rw [link_eq r s hi hj]
  unfold likelihood
  rw [show c+y-s i = y+gap s i/2 by unfold c gap;ring,
    show c+y-s (i+1) = y-gap s i/2 by unfold c gap;ring,
    show c+y-s (i-1) = y+gap s i/2+gap s (i-1) by unfold c gap;rw [Nat.sub_add_cancel hi];ring,
    show c+y-s (i+2) = y-gap s i/2-gap s (i+1) by unfold c gap;ring]
  exact h

def MixedEntries (r : ℝ) (T : DP.Tables) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 16 → ∀ j : ℕ, 320 ≤ j → j ≤ 720 → ∀ p q,
    (T.mixed (i+1) j p q:ℝ)/10^12 ≤ mixedTable r i j p q

def floorMixed (r : ℝ) (i j : ℕ) (p q : DP.Bin) :=
  ⌊mixedTable r (i-1) j p q * 10^12⌋₊

theorem floorMixed_bound (r : ℝ) (T : DP.Tables) :
    MixedEntries r {T with mixed := floorMixed r} := by
  intro i _ _ j _ _ p q
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
  simp only [floorMixed,Nat.add_sub_cancel]
  have hw (j) : 0 < weight r j := exp_pos _
  have hn : 0 ≤ mixedTable r i j p q := by
    unfold mixedTable mixedSum
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num)
      (mixedCell_nonneg (hw _) (hw _) (hw _) (hw _) _ _ _ _)
  exact Nat.floor_le (by positivity)

theorem mixedBound_of_entries {r : ℝ} {T : DP.Tables} (h : MixedEntries r T) :
    MixedBound r T := by
  intro s hs z hz
  unfold mixedInteractions
  rw [Nat.cast_sum,Finset.sum_div]
  change _ ≤ ∫ y, ∑ i ∈ Finset.range 18, mixedLink r s i y
  rw [integral_finsetSum _ (fun i hi => mixedLink_integrable r s (Finset.mem_range.mp hi))]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hn : 0 ≤ ∫ y, mixedLink r s i y := integral_nonneg (mixedLink_nonneg _ _ _)
  change ((DP.four T (i+1) _ (scaledSpacing s z i)
    (DP.bucket (scaledSpacing s z (i+1))):ℕ):ℝ) / 10^12 ≤ _
  unfold DP.four
  split
  next hg =>
    have h1 : 1 ≤ i := by omega
    have h2 : i ≤ 16 := by omega
    have hpv : DP.prev (code s z) i = code s z (i-1) := by
      cases i with
      | zero => omega
      | succ k => rfl
    rw [hpv]
    have eq : DP.spacing (code s z (i-1)) (code s z i) = scaledSpacing s z (i-1) := by
      unfold scaledSpacing; rw [Nat.sub_add_cancel h1]
    rw [eq]
    cases hp : DP.bucket (scaledSpacing s z (i-1)) with
    | none => simpa using hn
    | some p =>
      cases hq : DP.bucket (scaledSpacing s z (i+1)) with
      | none => simpa using hn
      | some q =>
        have hx := spacing_error s hz i hg.2.2.2
        have he : ((scaledSpacing s z i).toNat:ℝ) = (scaledSpacing s z i:ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ scaledSpacing s z i by omega)
        apply le_trans (h i h1 h2 (scaledSpacing s z i).toNat (by omega) (by omega) p q)
        apply mixedTable_le r hs h1 h2 (by omega) p q _ (bucket_gap s hz hp) (bucket_gap s hz hq)
        rw [he]
        exact hx.le
  next => simpa using hn

end
end Witsenhausen.ChainCertificate
