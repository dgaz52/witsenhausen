module

public import Witsenhausen.DegreeCache

@[expose] public section

/-! The second degree sweep has the same arithmetic budget as the first.
For each pass, reserve a degree read and write budget for every stage
visited. This overcounts writes because the cache is filled only once.
The replacement table is extensionally identical at each stage. -/
namespace Witsenhausen.Numeric.DegreeCache
open TableTraffic OutputWords

theorem store_eq (k σ : ℚ) (p : ℕ) :
    TableStorage.pack (table k σ p) = TableStorage.store k σ p := by
  rw [table_eq]
  rfl

theorem pass_eq (k σ : ℚ) (p : ℕ)
    (r : RectIdx (params k σ p).m (params k σ p).l) :
    let a := TableStorage.pack (table k σ p)
    let n := scale k σ p
    ((minimum a n).value,(score a n r).value) = (passJob k σ p r).value := by
  rw [store_eq]
  rfl

theorem first_visit (k σ : ℚ) (p : ℕ) : 1 ≤ (counted k σ p).2 := by
  have h (f : ℕ → Bool) (n : ℕ) (hn : 0 < n) : 1 ≤ (Search.scan f 0 n).2 := by
    cases n with
    | zero => omega
    | succ n => rw [Search.scan]; split <;> simp
  dsimp only [counted,Search.search]
  exact h _ _ (by positivity)

def sweep (k σ : ℚ) (p : ℕ) :=
  ∑ q ∈ Finset.range (p+1), (SetupCost.setup (params k σ q)).2

def io (k σ : ℚ) (p : ℕ) :=
  (counted k σ p).2 * (∑ q ∈ Finset.range (p+1), transferPrice k σ q) +
    transferPrice k σ p

theorem write_covered (k σ : ℚ) (p : ℕ) :
    (∑ q ∈ Finset.range (p+1), transferPrice k σ q) ≤ io k σ p :=
  (Nat.le_mul_of_pos_left _ (first_visit k σ p)).trans (Nat.le_add_right _ _)

theorem io_le (k σ : ℚ) (p : ℕ) : io k σ p ≤ 2*traffic k σ p := by
  rw [traffic,mul_add,mul_left_comm 2]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (transferPrice_le _ _ _)
  rw [perVisit,Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => transferPrice_le _ _ _

theorem sweep_traffic (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    sweep k σ p + traffic k σ p ≤ (solveBinary k σ hk hs p).2 := by
  have he : sweep k σ p ≤ (PrefixCost.execute k σ p).2 := by
    dsimp only [PrefixCost.execute,sweep]
    omega
  dsimp only [solveBinary]
  apply le_trans _ (Nat.le_add_right _ _)
  rw [StageCost.execute_eq k σ hk hs p,TableTraffic.execute_eq k σ hk hs p]
  exact le_trans (Nat.add_le_add he le_rfl) (Nat.le_add_right _ _)

def chargedOutput (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :=
  let a := solveBinary k σ hk hs p
  (a.1, a.2 + sweep k σ p + io k σ p)

/-- Binary output with both degree sweeps and indexed cache transfers.
The cache replacement uses table_eq, mass_eq and noise_eq. The machine
model still omits internal arithmetic scratch traffic, allocation, padding
selection and general control instructions. -/
theorem solver_with_cache (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, interpret (chargedOutput k σ hk hs p).1 = solve k σ p ∧
      (chargedOutput k σ hk hs p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,hA⟩ := binary_solver k σ hk hs
  refine ⟨A+2,fun p => ⟨(hA p).1,?_⟩⟩
  have hsweep := sweep_traffic k σ hk hs p
  have hi := io_le k σ p
  have hb := (hA p).2
  calc
    _ ≤ 2^(A*(p+1)^2)*4 := by dsimp only [chargedOutput]; omega
    _ = 2^(A*(p+1)^2+2) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have : 0 < (p+1)^2 := by positivity
      rw [add_mul]
      omega)

end Witsenhausen.Numeric.DegreeCache
