module
public import Witsenhausen.ContinuousKnots
@[expose] public section

/-! Reflection of the finite chain preserves the entire lower objective,
including the neighboring cross terms in the observation density. -/

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen.ChainCertificate

noncomputable def reflectChain (s : ℕ → ℝ) (i : ℕ) := -s (18-i)

theorem reflectChain_mono {s : ℕ → ℝ} (hs : Monotone s) : Monotone (reflectChain s) :=
  fun _ _ hij => neg_le_neg (hs (Nat.sub_le_sub_left hij _))

private lemma reflect_source (z : ℝ) {i : ℕ} (hi : i ≤ 18) :
    source (-z) i = -source z (18-i) := by
  unfold source
  rw [Nat.cast_sub hi]
  push_cast
  ring

private lemma reflect_weight (z : ℝ) {i : ℕ} (hi : i ≤ 18) :
    weight (-z) i = weight z (18-i) := by
  unfold weight
  rw [reflect_source z hi, neg_sq]

private lemma reflect_likelihood (z y : ℝ) (s : ℕ → ℝ) {i : ℕ} (hi : i ≤ 18) :
    likelihood (weight (-z)) (reflectChain s) y i =
      likelihood (weight z) s (-y) (18-i) := by
  unfold likelihood reflectChain
  rw [reflect_weight z hi]
  have e : y - -s (18-i) = -(-y-s (18-i)) := by ring
  rw [e]
  simp only [gaussianPDFReal, sub_zero, neg_sq]

private lemma reflect_gap (s : ℕ → ℝ) {k : ℕ} (hk : k < 18) :
    gap (reflectChain s) k = gap s (17-k) := by
  unfold gap reflectChain
  rw [show 18-(k+1) = 17-k by omega, show 18-k = 17-k+1 by omega]
  ring

private lemma coeff_flip (A B C : ℝ) : coeff A B C = coeff C B A := by
  unfold coeff
  rw [mul_comm A C, show A+B+C = C+B+A by ring]


private abbrev vertices := Finset.range 19

private noncomputable def squarePart (w s : ℕ → ℝ) (k : ℕ) :=
  coeff (mass vertices w k + previous vertices w k) 0
    (mass vertices w (k+1) + mass vertices w (k+2)) * gap s k ^ 2

private noncomputable def crossPart (w s : ℕ → ℝ) (k : ℕ) :=
  coeff (previous vertices w k) (mass vertices w k) (mass vertices w (k+1)) *
    (2 * gap s (k-1) * gap s k)

private lemma mass_flip {w t : ℕ → ℝ} (hw : ∀ i ≤ 18, t i = w (18-i))
    {k : ℕ} (hk : k ≤ 18) : mass vertices t k = mass vertices w (18-k) := by
  have hl : k < 19 := by omega
  have hr : 18-k < 19 := by omega
  simp [mass,vertices,hl,hr,hw k hk]

private lemma square_flip {w t : ℕ → ℝ} (hw : ∀ i ≤ 18, t i = w (18-i))
    (s : ℕ → ℝ) {k : ℕ} (hk : k < 18) :
    squarePart t (reflectChain s) k = squarePart w s (17-k) := by
  have h₁ : previous vertices t k = mass vertices w (17-k+2) := by
    by_cases hz : k = 0
    · subst k
      norm_num [previous,mass,vertices]
    · rw [previous, ite_eq_right hz]
      rw [mass_flip hw (by omega), show 18-(k-1) = 17-k+2 by omega]
  have h₂ : mass vertices t (k+2) = previous vertices w (17-k) := by
    by_cases hz : k = 17
    · subst k
      norm_num [previous,mass,vertices]
    · rw [previous, ite_eq_right (show 17-k ≠ 0 by omega), mass_flip hw (by omega),
        show 18-(k+2) = 17-k-1 by omega]
  unfold squarePart
  rw [reflect_gap s hk, h₁, h₂, mass_flip hw (show k ≤ 18 by omega),
    mass_flip hw (show k+1 ≤ 18 by omega), show 18-k = 17-k+1 by omega,
    show 18-(k+1) = 17-k by omega, coeff_flip]

private lemma cross_flip {w t : ℕ → ℝ} (hw : ∀ i ≤ 18, t i = w (18-i))
    (s : ℕ → ℝ) {k : ℕ} (hk : k < 17) :
    crossPart t (reflectChain s) (k+1) = crossPart w s (16-k+1) := by
  simp only [crossPart,previous,Nat.add_one_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
  rw [mass_flip hw (show k ≤ 18 by omega), mass_flip hw (show k+1 ≤ 18 by omega),
    mass_flip hw (show k+1+1 ≤ 18 by omega), reflect_gap s (show k < 18 by omega),
    reflect_gap s (show k+1 < 18 by omega), show 18-k = 16-k+1+1 by omega,
    show 18-(k+1) = 16-k+1 by omega, show 18-(k+1+1) = 16-k by omega,
    show 17-k = 16-k+1 by omega, show 17-(k+1) = 16-k by omega, coeff_flip]
  ring

private lemma local_sum_flip {w t : ℕ → ℝ} (hw : ∀ i ≤ 18, t i = w (18-i)) (s : ℕ → ℝ) :
    (∑ k ∈ Finset.range 18, localCharge vertices t (reflectChain s) k) =
      ∑ k ∈ Finset.range 18, localCharge vertices w s k := by
  have e (u a : ℕ → ℝ) :
      (∑ k ∈ Finset.range 18, localCharge vertices u a k) =
      (∑ k ∈ Finset.range 18, squarePart u a k) +
      ∑ k ∈ Finset.range 17, crossPart u a (k+1) := by
    have hz : crossPart u a 0 = 0 := by simp [crossPart,previous,coeff]
    change (∑ k ∈ Finset.range 18, (squarePart u a k + crossPart u a k)) = _
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' (crossPart u a) 17, hz, add_zero]
  rw [e,e]
  congr 1
  · refine Eq.trans ?_ (Finset.sum_range_reflect (squarePart w s) 18)
    exact Finset.sum_congr rfl fun k hk => square_flip hw s (Finset.mem_range.mp hk)
  · refine Eq.trans ?_ (Finset.sum_range_reflect (fun i => crossPart w s (i+1)) 17)
    exact Finset.sum_congr rfl fun k hk => cross_flip hw s (Finset.mem_range.mp hk)

theorem fourDensity_reflection (z y : ℝ) (s : ℕ → ℝ) :
    fourDensity (Finset.range 19) (weight (-z)) (reflectChain s) 18 y =
      fourDensity (Finset.range 19) (weight z) s 18 (-y) :=
  local_sum_flip (fun _ hi => reflect_likelihood z y s hi) s

theorem chainObjective_reflection (z : ℝ) (s : ℕ → ℝ) :
    chainObjective (-z) (reflectChain s) = chainObjective z s := by
  unfold chainObjective
  simp_rw [fourDensity_reflection]
  rw [integral_neg_eq_self]
  congr 1
  refine Eq.trans ?_ (Finset.sum_range_reflect
    (fun i => weight z i * (1/25 * (s i - source 0 i)^2 + allowance)) 19)
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ 18 := by have := Finset.mem_range.mp hi; omega
  have he := reflect_source 0 h
  rw [neg_zero] at he
  rw [reflect_weight z h, reflectChain,he]
  change _ = weight z (18-i) * (1/25 * (s (18-i) - source 0 (18-i))^2 + allowance)
  ring

private lemma candidates_subset (z : ℝ) : candidates z ⊆ candidates (-z) := by
  rintro v (h|⟨s,hs,rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨reflectChain s, reflectChain_mono hs, by rw [chainObjective_reflection]⟩

theorem candidates_reflection (z : ℝ) : candidates (-z) = candidates z := by
  exact Subset.antisymm (by simpa using candidates_subset (-z)) (candidates_subset z)

theorem nodeFloor_reflection {j : ℕ} (hj : j ≤ 80) : nodeFloor (80-j) = nodeFloor j := by
  have hk : knot (80-j) = -knot j := by
    unfold knot
    rw [Nat.cast_sub hj]
    push_cast
    ring
  unfold nodeFloor
  rw [hk, candidates_reflection]

theorem ordinate_reflection {j : ℕ} (hj : j ≤ 80) : ordinate (80-j) = ordinate j := by
  unfold ordinate nodeValue
  rw [show 40-(80-j)+(80-j-40) = 40-j+(j-40) by omega]

theorem nodes_iff_half :
    (∀ j ≤ 80, ordinate j ≤ nodeFloor j) ↔
    (∀ i ≤ 40, ordinate (40+i) ≤ nodeFloor (40+i)) := by
  constructor
  · exact fun h i hi => h _ (by omega)
  · intro h j hj
    rcases le_total j 40 with hj' | hj'
    · have ht := h (40-j) (by omega)
      rw [show 40+(40-j) = 80-j by omega, ordinate_reflection hj, nodeFloor_reflection hj] at ht
      exact ht
    · simpa only [show 40+(j-40) = j by omega] using h (j-40) (by omega)

theorem lower_of_verified_half_nodes
    (h : ∀ i ≤ 40, ordinate (40+i) ≤ nodeFloor (40+i)) :
    0.1561947 < controlMinCost (1/25) 5 :=
  lower_of_verified_nodes (nodes_iff_half.mpr h)

/-- A direct sufficient certificate on the nonnegative half of the mesh.
Each knot is expressed in the units used by the finite computation. -/
theorem lower_of_verified_chains
    (h : ∀ i ≤ 40, ∀ s : ℕ → ℝ, Monotone s →
      ordinate (40+i) ≤ chainObjective ((i:ℝ)*(203/6400)) s) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply lower_of_verified_half_nodes
  intro i hi
  unfold nodeFloor
  apply le_csInf (show (candidates (knot (40+i))).Nonempty from ⟨_, mem_insert _ _⟩)
  rintro v (rfl|⟨s,hs,rfl⟩)
  · exact ordinate_le _
  · rw [show knot (40+i) = (i:ℝ)*(203/6400) by unfold knot; push_cast; ring]
    exact (h i hi s hs).trans (le_max_right _ _)

end Witsenhausen.ChainCertificate

