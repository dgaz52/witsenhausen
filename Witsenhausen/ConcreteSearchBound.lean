module

public import Witsenhausen.MeshGrowth
public import Witsenhausen.SearchComplexity
public import Witsenhausen.PrefixSearch

@[expose] public section


/-!
# Size of the cumulative search for fixed rational parameters

The budget charges every candidate prefix, even if an earlier one passes.
Its unit price B must include local arithmetic and an allocation for overhead.
The count here bounds the budget and does not supply a bit-cost semantics
for the rational arithmetic primitives.
-/

namespace Witsenhausen.Numeric

open RationalTables

def prefixLength (k σ : ℚ) (p : ℕ) : ℕ :=
  maxH (fun q => if q = 0 then 0 else
    ((Finset.range ((params k σ q).m+1)).sup fun j =>
      (Finset.range (params k σ q).l).sup fun r => Nat.pair j r) + 1) p

theorem prefixLength_eq (k σ : ℚ) (p : ℕ) (a : ℕ → Stage)
    (hm : ∀ q, (a q).m = (params k σ q).m)
    (hl : ∀ q, (a q).l = (params k σ q).l) :
    prefixLength k σ p = maxH (horizon a) p := by
  unfold prefixLength
  apply congrArg (fun H => maxH H p)
  funext q
  simp only [horizon, hm, hl]

theorem prefixLength_le (k σ : ℚ) (p d : ℕ)
    (hm : ∀ q ≤ p, (params k σ q).m + 1 ≤ d)
    (hl : ∀ q ≤ p, (params k σ q).l ≤ d) :
    prefixLength k σ p ≤ d^2 := by
  unfold prefixLength
  refine Finset.sup_le fun q hq => ?_
  have hqp := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  have hd : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) (hm q hqp)
  split
  · exact Nat.zero_le _
  · have hpos : 0 < d^2 := by positivity
    apply Nat.succ_le_of_lt
    rw [← Nat.le_sub_one_iff_lt hpos]
    refine Finset.sup_le fun j hj => Finset.sup_le fun r hr => ?_
    have hjd := lt_of_lt_of_le (Finset.mem_range.mp hj) (hm q hqp)
    have hrd := lt_of_lt_of_le (Finset.mem_range.mp hr) (hl q hqp)
    have hmax : max j r + 1 ≤ d := Nat.succ_le_of_lt (max_lt hjd hrd)
    have := lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq j r) (Nat.pow_le_pow_left hmax 2)
    omega

def rectangleMax (k σ : ℚ) (p : ℕ) : ℕ :=
  maxH (fun q => Fintype.card (RectIdx (params k σ q).m (params k σ q).l)) p

theorem dimensions_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p : ℕ, prefixLength k σ p ≤ C^2*(p+1)^2 ∧
      rectangleMax k σ p ≤ 2^(C^2*(p+1)^2) := by
  obtain ⟨C, hc⟩ := indices_linear k σ hk hs
  refine ⟨C, fun p => ?_⟩
  have hm (q : ℕ) (hq : q ≤ p) := (hc q).1.trans (Nat.mul_le_mul_left C (Nat.succ_le_succ hq))
  have hl (q : ℕ) (hq : q ≤ p) := (hc q).2.trans (Nat.mul_le_mul_left C (Nat.succ_le_succ hq))
  unfold rectangleMax
  rw [← mul_pow]
  refine ⟨prefixLength_le k σ p _ hm hl, Finset.sup_le fun q hq => ?_⟩
  have he := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  rw [Search.rectangle_count, sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hm q he) (hl q he))

def concreteBudget (k σ : ℚ) (p B : ℕ) : ℕ :=
  Search.budget (2^prefixLength k σ p) p (rectangleMax k σ p)
    (maxH (fun q => max 1 (params k σ q).nu) p)
    (maxH (fun q => max 1 (params k σ q).nt) p) B

private theorem grid_bound (f : ℕ → ℕ) (E p : ℕ)
    (hf : ∀ q, f q ≤ 2^(E*(q+1)^2)) :
    maxH (fun q => max 1 (f q)) p ≤ 2^(E*(p+1)^2) := by
  refine Finset.sup_le fun q hq => max_le (Nat.one_le_two_pow) ?_
  have hqp := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  exact (hf q).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left E (Nat.pow_le_pow_left (Nat.succ_le_succ hqp) 2)))

private theorem search_budget_aux (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (E A : ℕ)
    (hmesh : ∀ p, (params k σ p).nu ≤ 2^(E*(p+1)^2) ∧
                  (params k σ p).nt ≤ 2^(E*(p+1)^2)) :
    ∃ K : ℕ, ∀ p B : ℕ, B ≤ 2^(A*(p+1)^2) →
      concreteBudget k σ p B ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C, hc⟩ := dimensions_bound k σ hk hs
  refine ⟨2*C^2 + 3*E + A + 2, fun p B hb => ?_⟩
  have hu := grid_bound (fun q => (params k σ q).nu) E p (fun q => (hmesh q).1)
  have ht := grid_bound (fun q => (params k σ q).nt) E p (fun q => (hmesh q).2)
  have h := Search.budget_bound (p := p) (A := 0)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hc p).1) (hc p).2 hu ht
    (show 1 ≤ (p+1)^0 by simp)
  have h' := Nat.mul_le_mul h hb
  rw [← pow_add] at h'
  simp only [Search.budget, mul_one] at h'
  refine h'.trans (Nat.pow_le_pow_right (by decide) ?_)
  nlinarith

/-- For each proposed exponential-quadratic local budget the complete
search budget also has an exponential-quadratic bound. -/
theorem search_budget_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (A : ℕ) :
    ∃ K : ℕ, ∀ p B : ℕ, B ≤ 2^(A*(p+1)^2) →
      concreteBudget k σ p B ≤ 2^(K*(p+1)^2) := by
  obtain ⟨E, h⟩ := mesh_growth k σ hk hs
  apply search_budget_aux k σ hk hs E A
  intro p
  have hm : (2:ℕ)^(E*(p+1)) ≤ 2^(E*(p+1)^2) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left E (by nlinarith)
  exact ⟨(h p).1.trans hm, (h p).2.1.trans hm⟩

/-- Unconditional bound on the number of row/action/noise triples
budgeted by the exhaustive cumulative search. -/
theorem search_triples_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p : ℕ, concreteBudget k σ p 1 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨K, h⟩ := search_budget_bound k σ hk hs 0
  exact ⟨K, fun p => h p 1 (by simp)⟩

end Witsenhausen.Numeric
