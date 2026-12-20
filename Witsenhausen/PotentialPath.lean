module
public import Witsenhausen.SmallBenchmark
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
open DP

/-! A path certificate using one baseline per symbol and sparse corrections.
At layer j, base j b bounds every prefix ending in b. A correction may
depend on the outgoing gap t, and on the next bucket q only where a
four-point term can occur. A cap keeps the correction below a prescribed
limit, so only incoming pairs within that limit require a local test. -/

structure Labels where
  base : ℕ → Symbol → ℕ
  cap : ℕ → Symbol → ℕ
  bump : ℕ → Symbol → ℕ → ℕ
  bonus : ℕ → Symbol → ℕ → Bin → ℕ

def window (t : ℤ) := 0 ≤ t ∧ (t ≤ 27 ∨ (400 ≤ t ∧ t ≤ 640))

instance (t : ℤ) : Decidable (window t) := by unfold window; infer_instance

def activeBin (j : ℕ) (t : ℤ) (q : Bin) :=
  j < 17 ∧ 400 ≤ t ∧ t ≤ 600 ∧ q.val < 4

instance (j : ℕ) (t : ℤ) (q : Bin) : Decidable (activeBin j t q) := by
  unfold activeBin
  infer_instance

def allowed (j : ℕ) (t : ℤ) : Option Bin → Prop
  | none => True
  | some q => activeBin j t q

def extra (P : Labels) (j : ℕ) (b : Symbol) (t : ℤ) (q : Option Bin) :=
  if j = 0 ∨ ¬window t then 0 else
    min (P.cap j b) (P.bump j b t.toNat +
      match q with
      | none => 0
      | some p => if activeBin j t p then P.bonus j b t.toNat p else 0)

def incoming (T : Tables) (P : Labels) (j : ℕ) (a b : Symbol) (q : Option Bin) :=
  P.base j a + extra P j a (spacing a b) q + DP.common T (j+1) a b

def near (T : Tables) (P : Labels) (j : ℕ) (a b : Symbol) :=
  incoming T P j a b none < P.base (j+1) b + P.cap (j+1) b

def localBound (T : Tables) (P : Labels) (j : ℕ) (a b : Symbol)
    (t : ℤ) (q : Option Bin) :=
  incoming T P j a b (bucket t) + triple T (j+2) (spacing a b) t +
    four T (j+2) (spacing a b) t q

structure Certificate (T : Tables) (P : Labels) (goal : ℕ) : Prop where
  initial : ∀ b, P.base 0 b ≤ T.effort 0 b
  pair : ∀ j < 18, ∀ a b, 0 ≤ spacing a b → P.base (j+1) b ≤ incoming T P j a b none
  close : ∀ j < 17, ∀ a b, 0 ≤ spacing a b → near T P j a b →
    ∀ c, window (spacing b c) → ∀ q, allowed (j+1) (spacing b c) q →
      P.base (j+1) b + extra P (j+1) b (spacing b c) q ≤
        localBound T P j a b (spacing b c) q
  finish : ∀ b, goal ≤ P.base 18 b

theorem extra_le (P : Labels) (j : ℕ) (b : Symbol) (t : ℤ) (q : Option Bin) :
    extra P j b t q ≤ P.cap j b := by
  unfold extra
  split
  · exact Nat.zero_le _
  · exact min_le_left _ _

theorem incoming_le (T : Tables) (P : Labels) (j : ℕ) (a b : Symbol) (q : Option Bin) :
    incoming T P j a b none ≤ incoming T P j a b q := by
  unfold incoming extra
  split
  · exact le_rfl
  exact Nat.add_le_add_right (Nat.add_le_add_left (min_le_min_left _
    (Nat.add_le_add_left (Nat.zero_le _) _)) _) _

theorem incoming_local (T : Tables) (P : Labels) (j : ℕ) (a b : Symbol)
    (t : ℤ) (q : Option Bin) :
    incoming T P j a b none ≤ localBound T P j a b t q :=
  (incoming_le T P j a b (bucket t)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

variable {T : Tables} {P : Labels} {goal : ℕ}

theorem Certificate.step (h : Certificate T P goal) (j : ℕ) (hj : j < 17)
    (a b c : Symbol) (hg : 0 ≤ spacing a b) (q : Option Bin) :
    P.base (j+1) b + extra P (j+1) b (spacing b c) q ≤
      localBound T P j a b (spacing b c) q := by
  by_cases hs : near T P j a b
  · by_cases ht : window (spacing b c)
    · have hc := h.close j hj a b hg hs c ht
      cases q with
      | none => exact hc none trivial
      | some q =>
        by_cases hq : activeBin (j+1) (spacing b c) q
        · exact hc (some q) hq
        have he : extra P (j+1) b (spacing b c) (some q) =
            extra P (j+1) b (spacing b c) none := by simp [extra,hq]
        have hn : four T (j+2) (spacing a b) (spacing b c) none = 0 := by
          unfold four
          split
          · cases bucket (spacing a b) <;> rfl
          · rfl
        rw [he]
        apply (hc none trivial).trans
        unfold localBound
        rw [hn]
        exact Nat.add_le_add_left (Nat.zero_le _) _
    · rw [show extra P (j+1) b (spacing b c) q = 0 by simp [extra,ht], Nat.add_zero]
      exact (h.pair _ (by omega) a b hg).trans (incoming_local _ _ _ _ _ _ _)
  · exact (Nat.add_le_add_left (extra_le _ _ _ _ _) _).trans
      ((le_of_not_gt hs).trans (incoming_local _ _ _ _ _ _ _))

theorem Certificate.prefix (h : Certificate T P goal) (s : ℕ → Symbol)
    (hs : ∀ j < 18, 0 ≤ spacing (s j) (s (j+1))) (j : ℕ) (hj : j < 18) :
    incoming T P j (s j) (s (j+1)) (bucket (spacing (s (j+1)) (s (j+2)))) ≤
      pathCost T s (j+1) := by
  induction j with
  | zero =>
    have h₀ := h.initial (s 0)
    rw [incoming,pathCost,Finset.sum_range_succ,Finset.sum_range_zero,localCost]
    simp only [extra,true_or,ite_true]
    omega
  | succ j ih =>
    have hprev := ih (by omega)
    have hnext := h.step j (by omega) (s j) (s (j+1)) (s (j+2)) (hs j (by omega))
      (bucket (spacing (s (j+2)) (s (j+3))))
    have hpath : pathCost T s (j+1+1) = pathCost T s (j+1) + localCost T s (j+1) := by
      unfold pathCost
      rw [Finset.sum_range_succ _ (j+1),add_assoc]
    rw [hpath,localCost,prev,incoming]
    unfold localBound at hnext
    norm_num only [Nat.add_assoc] at hnext hprev ⊢
    omega

theorem Certificate.valid (h : Certificate T P goal) : Budget.Valid goal T := by
  intro s hs
  exact (h.finish (s 18)).trans ((h.pair 17 (by decide) _ _ (hs 17 (by decide))).trans
    ((incoming_le _ _ _ _ _ _).trans (h.prefix s hs 17 (by decide))))

def nodeGoal (k : ℕ) := nodeValue (40+k) - 220000

def nodeData (k : ℕ) := Grid.Sparse.restrict (charges k)

theorem node_valid (k : ℕ) (h : Certificate (nodeData k) P (nodeGoal k)) :
    Budget.Valid (nodeGoal k) (nodeTables k) :=
  (charges_valid k).sparse.valid h.valid

theorem sharp_lower (h : ∀ k ≤ 40, ∃ P, Certificate (nodeData k) P (nodeGoal k)) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply Budget.lower_of_close (T := nodeGoal)
  · intro i _
    unfold nodeGoal
    omega
  · intro i hi
    obtain ⟨P,hp⟩ := h i (by omega)
    exact node_valid i hp

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
