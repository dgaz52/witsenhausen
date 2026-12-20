module
public import Witsenhausen.SparseBenchmark
@[expose] public section

/-! Transfer one-sided certificates along pointwise lower bounds on all
five components of a cost table. No ordering of search results is needed. -/

namespace Witsenhausen.ChainCertificate.DP

structure Dominated (U T : Tables) : Prop where
  effort : ∀ i a, U.effort i a ≤ T.effort i a
  binary : ∀ i j, U.binary i j ≤ T.binary i j
  left : ∀ i g t, U.left i g t ≤ T.left i g t
  right : ∀ i g t, U.right i g t ≤ T.right i g t
  mixed : ∀ i t p q, U.mixed i t p q ≤ T.mixed i t p q

namespace Dominated
variable {U T V : Tables}

theorem trans (h : Dominated U T) (k : Dominated T V) : Dominated U V :=
  ⟨fun i a => (h.effort i a).trans (k.effort i a),
    fun i j => (h.binary i j).trans (k.binary i j),
    fun i g t => (h.left i g t).trans (k.left i g t),
    fun i g t => (h.right i g t).trans (k.right i g t),
    fun i t p q => (h.mixed i t p q).trans (k.mixed i t p q)⟩

theorem common_le (h : Dominated U T) (i : ℕ) (b c : Symbol) :
    common U i b c ≤ common T i b c := by
  unfold common
  apply Nat.add_le_add (h.effort i c)
  split
  · exact le_rfl
  · exact h.binary _ _

theorem triple_le (h : Dominated U T) (i : ℕ) (g t : ℤ) :
    triple U i g t ≤ triple T i g t := by
  unfold triple
  split
  · apply Nat.add_le_add
    · split
      · exact h.left _ _ _
      · exact le_rfl
    · split
      · exact h.right _ _ _
      · exact le_rfl
  · exact le_rfl

theorem four_le (h : Dominated U T) (i : ℕ) (g t : ℤ) (q : Option Bin) :
    four U i g t q ≤ four T i g t q := by
  unfold four
  split
  · cases bucket g <;> cases q <;> simp
    exact h.mixed _ _ _ _
  · exact le_rfl

theorem path_le (h : Dominated U T) (s : ℕ → Symbol) (n : ℕ) :
    pathCost U s n ≤ pathCost T s n := by
  apply Nat.add_le_add (h.effort _ _)
  refine Finset.sum_le_sum fun j _ => ?_
  exact Nat.add_le_add (Nat.add_le_add (h.triple_le _ _ _) (h.four_le _ _ _ _))
    (h.common_le _ _ _)

theorem valid (h : Dominated U T) {v : ℕ} (hv : Rational.Budget.Valid v U) :
    Rational.Budget.Valid v T :=
  fun s hs => (hv s hs).trans (h.path_le s 18)

theorem capped (h : Dominated U T) (limit : ℕ) :
    Rational.Budget.Valid (Capped.compute limit U) T :=
  h.valid (Capped.compute_le limit U)

open Rational.Fixed.Grid.Sparse in
theorem sparse (h : Dominated U T) : Dominated (restrict U) T := by
  refine ⟨h.effort,h.binary,?_,?_,?_⟩
  · intro i g t
    simp only [restrict]
    split
    · exact h.left _ _ _
    · exact Nat.zero_le _
  · intro i g t
    simp only [restrict]
    split
    · exact h.right _ _ _
    · exact Nat.zero_le _
  · intro i t p q
    simp only [restrict]
    split
    · exact h.mixed _ _ _ _
    · exact Nat.zero_le _

end Dominated
end Witsenhausen.ChainCertificate.DP
