module

public import Witsenhausen.ChainDP

@[expose] public section

/-!
# Separate vertex effort from adjacent-link interactions

The interaction at index i belongs to the link from i to i + 1.
The triple and four-point tables retain the guards of the integer recurrence.
-/
namespace Witsenhausen.ChainCertificate.DP

def interaction (T : Tables) (s : ℕ → Symbol) (i : ℕ) : ℕ :=
  let g := spacing (prev s i) (s i)
  let t := spacing (s i) (s (i+1))
  let q := bucket (spacing (s (i+1)) (s (i+2)))
  (if s i = overflow ∨ s (i+1) = overflow then 0 else T.binary (i+1) t.toNat) +
    triple T (i+1) g t + four T (i+1) g t q

theorem local_split (T : Tables) (s : ℕ → Symbol) (i : ℕ) :
    localCost T s i = T.effort (i+1) (s (i+1)) + interaction T s i := by
  dsimp only [localCost,common,interaction]
  ac_rfl

theorem prefix_sum (T : Tables) (s : ℕ → Symbol) (n : ℕ) :
    pathCost T s n = (∑ i ∈ Finset.range (n+1), T.effort i (s i)) +
      ∑ i ∈ Finset.range n, interaction T s i := by
  induction n with
  | zero => simp [pathCost]
  | succ n ih =>
    have h : pathCost T s (n+1) = pathCost T s n + localCost T s n := by
      rw [pathCost,pathCost,Finset.sum_range_succ,add_assoc]
    rw [h,ih,local_split,Finset.sum_range_succ _ (n+1)]
    rw [Finset.sum_range_succ (interaction T s) n]
    ac_rfl

theorem path_sum (T : Tables) (s : ℕ → Symbol) :
    pathCost T s 18 = (∑ i ∈ Finset.range 19, T.effort i (s i)) +
      ∑ i ∈ Finset.range 18, interaction T s i :=
  prefix_sum T s 18

theorem result_le_split (T : Tables) (s : ℕ → Symbol)
    (hs : ∀ j < 18, 0 ≤ spacing (s j) (s (j+1))) :
    result T ≤ (∑ i ∈ Finset.range 19, T.effort i (s i)) +
      ∑ i ∈ Finset.range 18, interaction T s i :=
  (nineteen_le T s hs).trans_eq (path_sum T s)

theorem interaction_overflow (T : Tables) (s : ℕ → Symbol) (i : ℕ)
    (h : s i = overflow ∨ s (i+1) = overflow) :
    interaction T s i = 0 := by
  have ht : spacing (s i) (s (i+1)) = 721 := by
    unfold spacing
    exact ite_eq_left h
  have hu (g : ℤ) : triple T (i+1) g 721 = 0 := by
    unfold triple
    exact ite_eq_right (by omega)
  have hv (g : ℤ) (q : Option Bin) : four T (i+1) g 721 q = 0 := by
    unfold four
    exact ite_eq_right (by omega)
  dsimp only [interaction]
  rw [ht,ite_eq_left h,hu,hv]

theorem interaction_first (T : Tables) (s : ℕ → Symbol) :
    interaction T s 0 = if s 0 = overflow ∨ s 1 = overflow then 0
      else T.binary 1 (spacing (s 0) (s 1)).toNat := by
  simp [interaction,triple,four]

theorem interaction_last (T : Tables) (s : ℕ → Symbol) :
    interaction T s 17 =
      (if s 17 = overflow ∨ s 18 = overflow then 0
        else T.binary 18 (spacing (s 17) (s 18)).toNat) +
      triple T 18 (spacing (s 16) (s 17)) (spacing (s 17) (s 18)) := by
  norm_num [interaction,four,prev]



/-- The nominal lookahead at index 17 never inspects a twentieth symbol. -/
theorem interaction_congr (T : Tables) (s t : ℕ → Symbol) (hst : ∀ i < 19, s i = t i)
    (i : ℕ) (hi : i < 18) : interaction T s i = interaction T t i := by
  by_cases h : i = 17
  · subst i
    rw [interaction_last, interaction_last, hst 16 (by decide), hst 17 (by decide),
      hst 18 (by decide)]
  have hp : prev s i = prev t i := by
    cases i with
    | zero => rfl
    | succ i => exact hst i (by omega)
  dsimp only [interaction]
  rw [hp,hst i (by omega),hst (i+1) (by omega),hst (i+2) (by omega)]

theorem path_congr (T : Tables) (s t : ℕ → Symbol) (hst : ∀ i < 19, s i = t i) :
    pathCost T s 18 = pathCost T t 18 := by
  rw [path_sum,path_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi => congrArg (T.effort i) (hst i (Finset.mem_range.mp hi)))
    (Finset.sum_congr rfl fun i hi => interaction_congr T s t hst i (Finset.mem_range.mp hi))

end Witsenhausen.ChainCertificate.DP
