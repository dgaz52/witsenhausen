module
public import Witsenhausen.TripleIntegral
public import Witsenhausen.MixedTable

@[expose] public section

/-!
# Allocating all triple terms without double counting

Group the corrections by the common vertex of two adjacent gaps. The
forward link uses the left increment, the reflected link uses the right
increment, and the two cross shares together never exceed the original
cross term.
-/

open MeasureTheory ProbabilityTheory Real Filter
namespace Witsenhausen.ChainCertificate
noncomputable section

def forward (r : ℝ) (s : ℕ → ℝ) (i : ℕ) :=
  trueTriple (weight r (i-1)) (weight r i) (weight r (i+1)) (gap s i) (gap s (i-1))

def reflected (r : ℝ) (s : ℕ → ℝ) (i : ℕ) :=
  trueTriple (weight r (i+1)) (weight r i) (weight r (i-1)) (gap s (i-1)) (gap s i)

def vertexCharge (w s : ℕ → ℝ) (i : ℕ) :=
  increment (w (i-1)) (w i) (w (i+1)) * gap s i ^ 2 +
  increment (w (i+1)) (w i) (w (i-1)) * gap s (i-1) ^ 2 +
  coeff (w (i-1)) (w i) (w (i+1)) * (2 * gap s (i-1) * gap s i)

theorem regroup (w s : ℕ → ℝ) :
    (∑ i ∈ Finset.range 18, triplePart (Finset.range 19) w s i) =
      ∑ j ∈ Finset.range 17, vertexCharge w s (j+1) := by
  let I := Finset.range 19
  let L := fun i => increment (previous I w i) (mass I w i) (mass I w (i+1)) * gap s i ^ 2 +
    coeff (previous I w i) (mass I w i) (mass I w (i+1)) * (2*gap s (i-1)*gap s i)
  let R := fun i => increment (mass I w (i+2)) (mass I w (i+1)) (mass I w i) * gap s i ^ 2
  have he (i) : triplePart I w s i = L i + R i := by unfold triplePart L R; ring
  have hl : L 0 = 0 := by simp [L,previous,increment,coeff]
  have hr : R 17 = 0 := by simp [R,I,mass,increment]
  change (∑ i ∈ Finset.range (17+1), triplePart I w s i) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' L,Finset.sum_range_succ R,
    hl,hr,add_zero,add_zero,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  simp [I,L,R,previous,mass,vertexCharge,Finset.mem_range,show j < 19 by omega,
    show j+1 < 19 by omega, show j+2 < 19 by omega]
  ring

private theorem oriented {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) :
    t^2 * (coeff u a b * (b/(a+b))) + crossShare t g * coeff u a b +
    (g^2 * (coeff b a u * (u/(a+u))) + crossShare g t * coeff b a u) ≤
    increment u a b * t^2 + increment b a u * g^2 + coeff u a b * (2*g*t) := by
  have he (x y z : ℝ) : coeff x y z * (z/(y+z)) = increment x y z := by
    unfold coeff increment
    rw [← mul_div_mul_comm,show x+y+z=y+z+x by ring,mul_comm (y+z+x)]
    ring
  have hc : coeff b a u = coeff u a b := by
    unfold coeff
    rw [mul_comm b,show b+a+u = u+a+b by ring]
  rw [he,he,hc]
  linarith only [mul_le_mul_of_nonneg_left (crossShare_le ht hg)
    (show 0 ≤ coeff u a b by unfold coeff; positivity)]

private theorem even_density (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def,sub_zero,neg_sq]

theorem vertex_bound (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) (i : ℕ) (hi : 1 ≤ i) (y : ℝ) :
    forward r s i (y-s i) + reflected r s i (s i-y) ≤
      vertexCharge (likelihood (weight r) s y) s i := by
  have hw (j : ℕ) : 0 ≤ likelihood (weight r) s y j :=
    mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  have hgap (j) : 0 ≤ gap s j := sub_nonneg.mpr (hs (Nat.le_succ _))
  dsimp only [forward,reflected,trueTriple,squareTerm,crossTerm,vertexCharge]
  rw [show y-s i+gap s (i-1)=y-s (i-1) by unfold gap;rw [Nat.sub_add_cancel hi]; ring,
    show y-s i-gap s i=y-s (i+1) by unfold gap;ring,
    show s i-y+gap s i= -(y-s (i+1)) by unfold gap;ring,
    show s i-y-gap s (i-1)= -(y-s (i-1)) by unfold gap;rw [Nat.sub_add_cancel hi];ring,
    show s i-y= -(y-s i) by ring,even_density,even_density,even_density]
  exact oriented (hw _) (hw _) (hw _) (hgap _) (hgap _)

theorem orientation_int (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) (i : ℕ) :
    Integrable (forward r s i) ∧ Integrable (reflected r s i) := by
  have hw (j) : 0 < weight r j := exp_pos _
  have hg (j) : 0 ≤ gap s j := sub_nonneg.mpr (hs (Nat.le_succ _))
  exact ⟨trueTriple_int (hw _).le (hw _) (hw _) (hg _) (hg _),
    trueTriple_int (hw _).le (hw _) (hw _) (hg _) (hg _)⟩

private theorem density_integrable (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) :
    Integrable (tripleDensity r s) := by
  have hi := (integrated (Finset.range 19) (weight r) s 18 (fun _ => 0)
    ⟨0, by simp⟩ (fun _ _ => exp_pos _) hs (fun _ _ => integrable_const _)).1
  have hm : Integrable (mixedDensity r s) :=
    integrable_finsetSum _ (fun i h => mixedLink_integrable r s (Finset.mem_range.mp h))
  have hb : Integrable (binaryTotal r s) := by
    apply integrable_finsetSum
    intro i _
    have hw (j) : 0 < weight r j := exp_pos _
    have h := (binaryDensity_integrable (hw i) (hw (i+1)) (gap s i)).comp_add_left (-s i)
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only [binaryDensity,likelihood,gap]
    rw [show -s i + y - (s (i+1) - s i) = y - s (i+1) by ring,
      show -s i+y = y-s i by ring]
  refine ((hi.sub hm).sub hb).congr (Eventually.of_forall fun y => ?_)
  simp [four_split]

theorem oriented_integrals (r : ℝ) {s : ℕ → ℝ} (hs : Monotone s) :
    (∑ j ∈ Finset.range 17, ((∫ y, forward r s (j+1) y) +
      ∫ y, reflected r s (j+1) y)) ≤ ∫ y, tripleDensity r s y := by
  let F := fun (j : ℕ) (y : ℝ) =>
    forward r s (j+1) (y-s (j+1)) + reflected r s (j+1) (s (j+1)-y)
  have hi (j : ℕ) : Integrable (F j) :=
    ((orientation_int r hs (j+1)).1.comp_sub_right _).add
      ((orientation_int r hs (j+1)).2.comp_sub_left _)
  have he (j : ℕ) : (∫ y, F j y) =
      (∫ y, forward r s (j+1) y) + ∫ y, reflected r s (j+1) y := by
    unfold F
    rw [integral_add ((orientation_int r hs (j+1)).1.comp_sub_right _)
      ((orientation_int r hs (j+1)).2.comp_sub_left _),integral_sub_right_eq_self,
      integral_sub_left_eq_self]
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (density_integrable r hs)
  intro y
  change _ ≤ tripleDensity r s y
  unfold tripleDensity
  rw [regroup]
  exact Finset.sum_le_sum fun j _ => vertex_bound r hs (j+1) (by omega) y

end
end Witsenhausen.ChainCertificate
