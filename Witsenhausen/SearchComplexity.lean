module

public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section


/-! # Finite cumulative search in Witsenhausen's counterexample -/
namespace Witsenhausen.Search

/-- Ascending search, with the exclusive bound as sentinel on failure. -/
def scan (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ × ℕ
  | 0 => (start, 0)
  | n+1 => if test start then (start, 1) else
      let z := scan test (start+1) n
      (z.1, z.2+1)

lemma scan_spec (test : ℕ → Bool) (a n : ℕ) :
    let z := scan test a n
    z.2 ≤ n ∧ a ≤ z.1 ∧ z.1 ≤ a+n ∧ (z.1 < a+n → test z.1 = true) ∧
      ∀ i, a ≤ i → i < z.1 → test i = false := by
  induction n generalizing a with
  | zero => simp [scan]; omega
  | succ n ih =>
    simp only [scan]
    split
    · simp_all
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih (a+1)
      refine ⟨by omega, by omega, by omega, fun h => h₄ (by omega), ?_⟩
      intro i hi hi'
      by_cases h : i = a
      · subst i; simp_all
      · exact h₅ i (by omega) hi'

def search (L p : ℕ) (test : ℕ → (ℕ → Bool) → Bool) : ℕ × ℕ :=
  scan (fun i => (List.range (p+1)).all (fun q => test q (natToBits L i))) 0 (2^L)

theorem search_correct {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ)
    (test : ℕ → (ℕ → Bool) → Bool)
    (ht : ∀ q ≤ p, ∀ s, test q s = true ↔ stageTest k σ q s) :
    let L := maxH (stageHorizon k σ) p
    natToBits L (search L p test).1 = selString k σ p := by
  let L := maxH (stageHorizon k σ) p
  let f := fun i => (List.range (p+1)).all (fun q => test q (natToBits L i))
  have hf (i : ℕ) : f i = true ↔ natToBits L i ∈ CumPass (stageTest k σ) p := by
    simp only [f, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, CumPass, Set.mem_ofPred_eq]
    exact ⟨fun h q hq => (ht q hq _).mp (h q hq), fun h q hq => (ht q hq _).mpr (h q hq)⟩
  obtain ⟨_,_,_,hpass,hmin⟩ := scan_spec f 0 (2^L)
  rw [selString_eq_lexSelect hk hσ p]
  unfold lexSelect lexSelectVal
  apply congrArg (natToBits L)
  let hex := exists_passing_natToBits (stageHorizon k σ) (stageTest k σ)
    (stageTest_depends_on_prefix k σ) (exists_passing_all_stageTest hk hσ) p
  let inst := Classical.decPred (fun i => i < 2^L ∧ natToBits L i ∈ CumPass (stageTest k σ) p)
  have hx := Nat.find_spec hex
  have hle : (scan f 0 (2^L)).1 ≤ Nat.find hex := by
    by_contra! h
    have := hmin _ (Nat.zero_le _) h
    exact Bool.noConfusion (this.symm.trans ((hf _).mpr hx.2))
  exact le_antisymm hle (Nat.find_min' hex ⟨lt_of_le_of_lt hle hx.1,
    (hf _).mp (hpass (by rw [zero_add]; exact lt_of_le_of_lt hle hx.1))⟩)



/-- A single square controls the union even for non-monotone stage dimensions. -/
theorem horizon_le (k σ : ℝ) (p d : ℕ)
    (hm : ∀ q ≤ p, stageM k σ q + 1 ≤ d)
    (hl : ∀ q ≤ p, stageL k σ q ≤ d) :
    maxH (stageHorizon k σ) p ≤ d^2 := by
  refine Finset.sup_le fun q hq => ?_
  have hqp := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  have hd : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) (hm q hqp)
  unfold stageHorizon
  split
  · exact Nat.zero_le _
  · have hpos : 0 < d^2 := by positivity
    apply Nat.succ_le_of_lt; rw [← Nat.le_sub_one_iff_lt hpos] -- use the predecessor of the square
    refine Finset.sup_le fun j hj => Finset.sup_le fun r hr => ?_
    have hjd := lt_of_lt_of_le (Finset.mem_range.mp hj) (hm q hqp)
    have hrd := lt_of_lt_of_le (Finset.mem_range.mp hr) (hl q hqp)
    have hmax : max j r + 1 ≤ d := Nat.succ_le_of_lt (max_lt hjd hrd)
    have := lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq j r) (Nat.pow_le_pow_left hmax 2)
    omega

/-- Maximum number of full-prefix tests executed by the search. -/
theorem search_count (L p : ℕ) (test : ℕ → (ℕ → Bool) → Bool) :
    (search L p test).2 ≤ 2^L :=
  (scan_spec _ _ _).1

/-- A conservative budget in units of bit work. Charge each visited prefix
at every stage for a full rescan of the table minimum and the candidate
table. U²T counts row/action/noise triples. B includes all local work and
amortized overhead per triple. -/
def budget (visits p rectangles U T B : ℕ) : ℕ :=
  visits * (p+1) * (rectangles+1) * (U^2 * T) * B

/-- Direct arithmetic bound, with no asymptotic notation. -/
theorem budget_bound {visits p rectangles U T B D G A : ℕ}
    (hv : visits ≤ 2^D) (hr : rectangles ≤ 2^D)
    (hu : U ≤ 2^G) (ht : T ≤ 2^G) (hb : B ≤ (p+1)^A) :
    budget visits p rectangles U T B ≤ 2^(2*D + 3*G + (A+1)*(p+1) + 1) := by
  have hp : p+1 ≤ 2^(p+1) := Nat.lt_two_pow_self.le
  have hs : rectangles + 1 ≤ 2^(D+1) := by
    have : 0 < 2^D := by positivity
    rw [pow_succ]
    omega
  unfold budget
  calc
    _ ≤ 2^D * 2^(p+1) * 2^(D+1) * ((2^G)^2 * 2^G) * (2^(p+1))^A :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hv hp) hs)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) ht)) (hb.trans (Nat.pow_le_pow_left hp A))
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring

theorem rectangle_count (m l : ℕ) :
    Fintype.card (RectIdx m l) = 2^((m+1)*l) := by
  simp [RectIdx, ← pow_mul, Nat.mul_comm]

theorem quadratic_search_bound (k σ : ℝ) (test : ℕ → (ℕ → Bool) → Bool)
    (p C E A U T B : ℕ)
    (hm : ∀ q ≤ p, stageM k σ q + 1 ≤ C*(q+1))
    (hl : ∀ q ≤ p, stageL k σ q ≤ C*(q+1))
    (hu : U ≤ 2^(E*(p+1))) (ht : T ≤ 2^(E*(p+1))) (hb : B ≤ (p+1)^A) :
    let L := maxH (stageHorizon k σ) p
    let tables := maxH (fun q => Fintype.card (RectIdx (stageM k σ q) (stageL k σ q))) p
    budget (search L p test).2 p tables U T B ≤
      2^((2*C^2 + 3*E + A + 2)*(p+1)^2) := by
  have hm' (q : ℕ) (hq : q ≤ p) := (hm q hq).trans (Nat.mul_le_mul_left C (Nat.succ_le_succ hq))
  have hl' (q : ℕ) (hq : q ≤ p) := (hl q hq).trans (Nat.mul_le_mul_left C (Nat.succ_le_succ hq))
  apply le_trans (budget_bound (D := (C*(p+1))^2) _ _ hu ht hb)
  · apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left (3*E + A + 1) (show p+1 ≤ (p+1)^2 by nlinarith)]
  · exact (search_count _ _ _).trans
      (Nat.pow_le_pow_right (by decide) (horizon_le k σ p _ hm' hl'))
  · refine Finset.sup_le fun q hq => ?_
    have he := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    rw [rectangle_count, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hm' q he) (hl' q he))




/-- Numerical stage data, including the score of each rectangle. -/
structure Stage where
  m : ℕ
  l : ℕ
  score : RectIdx m l → ℚ

def minimum (d : Stage) (p : ℕ) : ℚ :=
  if p = 0 then 0 else Finset.univ.inf' (rectIdx_univ_nonempty d.m d.l) d.score

def rectangle (d : Stage) (s : ℕ → Bool) : RectIdx d.m d.l :=
  fun j => ⟨prefixVal d.l (bitAt s j.val), prefixVal_lt _ _⟩

def horizon (d : Stage) (p : ℕ) : ℕ :=
  if p = 0 then 0 else
    ((Finset.range (d.m+1)).sup fun j =>
      (Finset.range d.l).sup fun r => Nat.pair j r) + 1

def passes (d : Stage) (p : ℕ) (s : ℕ → Bool) : Bool :=
  if p = 0 then true else
    decide (d.score (rectangle d s) ≤ minimum d p + 8 * ((1/2:ℚ)^p/32))

/-- Given rational table data only, return the value and selected rectangle. -/
def solve (data : ℕ → Stage) (p : ℕ) : ℚ × RectIdx (data p).m (data p).l :=
  let L := maxH (fun q => horizon (data q) q) p
  let index := (search L p (fun q => passes (data q) q)).1
  (minimum (data p) p, rectangle (data p) (natToBits L index))

noncomputable def analyticStage (k σ : ℝ) (p : ℕ) : Stage :=
  ⟨stageM k σ p, stageL k σ p, tableScore k σ p⟩

theorem passes_iff (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) :
    passes (analyticStage k σ p) p s = true ↔ stageTest k σ p s := by
  by_cases hp : p = 0
  · simp [passes, stageTest, hp]
  simp only [passes, stageTest, hp, ↓reduceIte, decide_eq_true_eq, stageEta, two_zpow_neg_nat]
  change tableScore k σ p (stringToRect k σ p s) ≤ vRat k σ p + 8 * ((1/2:ℚ)^p/32) ↔ _
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem solve_correct {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) :
    solve (analyticStage k σ) p = (vRat k σ p, selRect k σ p) := by
  have h := search_correct hk hσ p (fun q => passes (analyticStage k σ q) q)
    (fun q _ => passes_iff k σ q)
  exact congrArg (fun s => (vRat k σ p, stringToRect k σ p s)) h

end Witsenhausen.Search

