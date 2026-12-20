module
public import Witsenhausen.TriplePrice
public import Witsenhausen.PotentialRaw
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Triples
open DP Batch

noncomputable def single (k u a b g t : ℕ) :=
  if Grid.Sparse.keepTriple g t then Tri.take k u a b g t 0 (Tri.length t) else 0

theorem single_le {k u a b : ℕ} (hk : k ≤ 40) (hu : u < 19) (ha : a < 19) (hb : b < 19)
    (g t : ℕ) : single k u a b g t ≤
      (if Grid.Sparse.keepTriple g t then
        if g ≤ 140 ∧ t ≤ 720 then triple18 (smallRows k) u a b g t else 0
      else 0) := by
  unfold single
  split
  · rename_i h
    simp only [Grid.Sparse.keepTriple,decide_eq_true_eq] at h
    rw [ite_eq_left (by omega : g ≤ 140 ∧ t ≤ 720),smallRows_eq]
    exact Tri.take_le hk hu ha hb h.1 h.2 _ _ (by omega)
  · exact le_rfl

noncomputable def amount (k i : ℕ) (g t : ℤ) :=
  if 2 ≤ i ∧ i < 19 ∧ t ≤ 720 ∧ g ≤ 720 then
    (if g ≤ 140 then single k (i-2) (i-1) i g.toNat t.toNat else 0) +
    (if t ≤ 140 then single k i (i-1) (i-2) t.toNat g.toNat else 0)
  else 0

theorem price_left {k i : ℕ} (hk : k ≤ 40) (hi : i < 19) (g t : ℕ) :
    single k (i-2) (i-1) i g t ≤ (nodeData k).left i g t :=
  single_le hk (by omega) (by omega) hi g t

theorem price_right {k i : ℕ} (hk : k ≤ 40) (hi : i < 19) (g t : ℕ) :
    single k i (i-1) (i-2) g t ≤ (nodeData k).right i g t :=
  single_le hk hi (by omega) (by omega) g t

theorem amount_le {k : ℕ} (hk : k ≤ 40) (i : ℕ) (g t : ℤ) :
    amount k i g t ≤ triple (nodeData k) i g t := by
  unfold amount
  split
  · rename_i h
    rw [triple,ite_eq_left (And.intro h.1 h.2.2)]
    apply Nat.add_le_add
    · split
      · exact price_left hk h.2.1 _ _
      · exact Nat.zero_le _
    · split
      · exact price_right hk h.2.1 _ _
      · exact Nat.zero_le _
  · exact Nat.zero_le _

noncomputable def word (k i : ℕ) (g : ℤ) :=
  fields 1073 fun l => amount k i g (gap l)

theorem word_le {k : ℕ} (hk : k ≤ 40) (i : ℕ) (g : ℤ) (l : ℕ) :
    lane l (word k i g) ≤ triple (nodeData k) i g (gap l) := by
  rw [word,fields_spec]
  split
  · exact (min_le_right _ _).trans (amount_le hk _ _ _)
  · exact Nat.zero_le _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Triples
