module

public import Witsenhausen.OptimalStrategiesAndCost
public import Witsenhausen.RationalTables

@[expose] public section


namespace Witsenhausen

/-- Search in increasing order, testing at most the supplied number of candidates. -/
def scanPrefix (accept : ℕ → Bool) (start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if accept start then some start else scanPrefix accept (start+1) n

theorem scanPrefix_first {accept : ℕ → Bool} {start n k : ℕ}
    (lo : start ≤ k) (hi : k < start+n) (yes : accept k = true)
    (least : ∀ j < k, accept j ≠ true) : scanPrefix accept start n = some k := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [scanPrefix]
    rcases lo.eq_or_lt with h | h
    · rw [h, ite_eq_left yes]
    · rw [ite_eq_right (least start h)]
      exact ih h (by omega)

/-- The first passing integer, whose big-endian bits form the selected prefix. -/
def prefixIndex (H : ℕ → ℕ) (test : ℕ → (ℕ → Bool) → Bool) (p : ℕ) : Option ℕ :=
  let L := maxH H p
  scanPrefix (fun k => (List.range (p+1)).all (fun q => test q (natToBits L k))) 0 (2^L)

def prefixSearch (H : ℕ → ℕ) (test : ℕ → (ℕ → Bool) → Bool) (p : ℕ) : ℕ → Bool :=
  natToBits (maxH H p) ((prefixIndex H test p).getD 0)

theorem prefixIndex_eq (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hne : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀)
    (test : ℕ → (ℕ → Bool) → Bool) (spec : ∀ q s, test q s = true ↔ Test q s)
    (p : ℕ) : prefixIndex H test p = some (lexSelectVal H Test hdep hne p) := by
  have ex := exists_passing_natToBits H Test hdep hne p
  have hs := @Nat.find_spec _ (Classical.decPred _) ex
  let K := lexSelectVal H Test hdep hne p
  have hk : K < 2 ^ maxH H p := hs.1
  unfold prefixIndex
  apply scanPrefix_first (Nat.zero_le _) (by simpa using hk)
  · apply List.all_eq_true.mpr
    intro q hq
    exact (spec q _).mpr (hs.2 q (Nat.le_of_lt_succ (List.mem_range.mp hq)))
  · intro j hj hjpass
    apply (Nat.not_le_of_gt hj)
    apply @Nat.find_min' _ (Classical.decPred _) ex j
    refine ⟨hj.trans hk, fun q hq => (spec q _).mp ?_⟩
    exact List.all_eq_true.mp hjpass q (List.mem_range.mpr (Nat.lt_succ_of_le hq))

theorem prefixSearch_eq_lexSelect (H : ℕ → ℕ) (Test : ℕ → (ℕ → Bool) → Prop)
    (hdep : ∀ p s₁ s₂, (∀ i < H p, s₁ i = s₂ i) → (Test p s₁ ↔ Test p s₂))
    (hne : ∃ s₀ : ℕ → Bool, ∀ p, Test p s₀)
    (test : ℕ → (ℕ → Bool) → Bool) (spec : ∀ q s, test q s = true ↔ Test q s)
    (p : ℕ) : prefixSearch H test p = lexSelect H Test hdep hne p := by
  unfold prefixSearch
  rw [prefixIndex_eq H Test hdep hne test spec p]
  rfl

theorem prefixSearch_eq_selString {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    (H : ℕ → ℕ) (hH : ∀ q, H q = stageHorizon k σ q)
    (test : ℕ → (ℕ → Bool) → Bool)
    (spec : ∀ q s, test q s = true ↔ stageTest k σ q s)
    (p : ℕ) : prefixSearch H test p = selString k σ p := by
  rw [funext hH, selString_eq_lexSelect hk hσ p]
  exact prefixSearch_eq_lexSelect _ _ _ _ test spec p

example : prefixIndex (fun _ => 3) (fun q s => s q) 1 = some 6 := by decide
example : prefixIndex (fun _ => 3) (fun _ _ => false) 1 = none := by decide



namespace RationalTables

structure Stage where
  n : ℕ
  t : ℕ
  m : ℕ
  l : ℕ
  data : Data n t m l

def Stage.rect (a : Stage) (s : ℕ → Bool) : RectIdx a.m a.l :=
  fun j => ⟨prefixVal a.l (bitAt s j.val), prefixVal_lt _ _⟩

def horizon (a : ℕ → Stage) (p : ℕ) : ℕ :=
  if p = 0 then 0 else
    ((Finset.range ((a p).m + 1)).sup fun j =>
      (Finset.range (a p).l).sup fun r => Nat.pair j r) + 1

def passes (a : ℕ → Stage) (p : ℕ) (s : ℕ → Bool) : Bool :=
  if p = 0 then true else pass (a p).data p ((a p).rect s)

/-- Executable on rational table descriptions for stages one through p. -/
def selectBits (a : ℕ → Stage) (p : ℕ) : ℕ → Bool :=
  prefixSearch (horizon a) (passes a) p

noncomputable def analyticStage (k σ : ℝ) (p : ℕ) : Stage :=
  ⟨_, _, _, _, entries k σ p⟩

theorem selectBits_correct {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) :
    selectBits (analyticStage k σ) p = selString k σ p := by
  apply prefixSearch_eq_selString hk hσ _ (fun _ => rfl)
  intro q s
  by_cases hz : q = 0
  · simp [hz, passes, stageTest]
  · unfold passes
    rw [ite_eq_right hz]
    exact pass_iff k σ q (by omega) s

def selectRect (a : ℕ → Stage) (p : ℕ) : RectIdx (a p).m (a p).l :=
  (a p).rect (selectBits a p)

theorem selectRect_correct {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) (p : ℕ) :
    selectRect (analyticStage k σ) p = selRect k σ p := by
  unfold selectRect
  rw [selectBits_correct hk hσ]
  rfl

end RationalTables
end Witsenhausen
