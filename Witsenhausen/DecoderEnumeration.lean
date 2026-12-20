module

public import Witsenhausen.UniquenessCriterion

@[expose] public section

/-!
# Finite evaluation of the decoder spread test

The algorithm enumerates two binary words and checks all stages through p.
A width test compares only rational numbers. Its equivalence with the stream
form does not require positivity, uniqueness or convergence.
-/

open MeasureTheory
namespace Witsenhausen.Numeric
open RationalTables

/-- Number of bits sufficient for all rectangles at stages zero through p. -/
def decoderWordLength (k σ : ℚ) (p : ℕ) : ℕ :=
  maxH (fun i =>
    let a := adaptiveStage k σ i
    ((Finset.range (a.m+1)).sup fun j =>
      (Finset.range a.l).sup fun r => Nat.pair j r) + 1) p

/-- A finite test with rational input and Boolean output. -/
def decoderTest (k σ y ε : ℚ) (p : ℕ) : Bool :=
  let L := decoderWordLength k σ p
  let ok := fun n : ℕ => ∀ i : Fin (p+1), passes (adaptiveStage k σ) i (natToBits L n) = true
  decide (∀ a b : Fin (2^L), ok a → ok b →
    (decoderBox k σ y p (natToBits L a)).2 - (decoderBox k σ y p (natToBits L b)).1 < ε)

private theorem decode_prefix_rect (k σ : ℚ) (p i : ℕ) (hi : i ≤ p) (s : ℕ → Bool) :
    let L := decoderWordLength k σ p
    let a := adaptiveStage k σ i
    a.rect (natToBits L (prefixVal L s)) = a.rect s := by
  let a := adaptiveStage k σ i
  funext j
  apply Fin.ext
  dsimp only [Stage.rect]
  rw [prefixVal_eq_iff]
  intro r hr
  apply natToBits_prefixVal_eq
  have h₁ := Finset.le_sup (f := fun t => Nat.pair j.val t) (Finset.mem_range.mpr hr)
  have h₂ := Finset.le_sup (f := fun u => (Finset.range a.l).sup (fun t => Nat.pair u t))
    (Finset.mem_range.mpr j.isLt)
  unfold decoderWordLength
  refine lt_of_lt_of_le ?_ (le_maxH _ hi)
  exact Nat.lt_succ_of_le (h₁.trans h₂)

theorem decoderTest_iff (k σ y ε : ℚ) (p : ℕ) :
    decoderTest k σ y ε p = true ↔ decoderSpread k σ y ε p := by
  let L := decoderWordLength k σ p
  let word := fun s => (⟨prefixVal L s, prefixVal_lt L s⟩ : Fin (2^L))
  let ok := fun n : ℕ => ∀ i : Fin (p+1), passes (adaptiveStage k σ) i (natToBits L n) = true
  have hword (s : ℕ → Bool) (hs : ∀ i ≤ p, passes (adaptiveStage k σ) i s = true) :
      ok (word s) := by
    intro i
    have hi := Nat.le_of_lt_succ i.isLt
    have h := hs i hi
    unfold passes at *
    rw [decode_prefix_rect k σ p i hi s]
    exact h
  have hbox (s : ℕ → Bool) :
      decoderBox k σ y p (natToBits L (word s)) = decoderBox k σ y p s := by
    dsimp only [decoderBox, word, L]
    rw [decode_prefix_rect k σ p p le_rfl s]
  unfold decoderTest
  rw [decide_eq_true_eq]
  constructor
  · intro h s t hs ht
    have e := h (word s) (word t) (hword s hs) (hword t ht)
    rw [hbox, hbox] at e
    exact e
  · intro h a b ha hb
    exact h _ _ (fun i hi => ha ⟨i,Nat.lt_succ_of_le hi⟩)
      (fun i hi => hb ⟨i,Nat.lt_succ_of_le hi⟩)

/-- A sufficient criterion for essential uniqueness expressed entirely by rational
observations and tolerances, natural stage indices and a finite Boolean test. -/
theorem unique_of_decoderTest {k σ : ℚ} (hk : 0 < k) (hs : 0 < σ)
    (h : ∀ y ε : ℚ, 0 < ε → ∀ N : ℕ, ∃ p ≥ N, decoderTest k σ y ε p = true)
    {a b c d : ℝ → ℝ} (ha : controlAdmissible σ a b) (hc : controlAdmissible σ c d)
    (hab : controlCost k σ a b = controlMinCost k σ)
    (hcd : controlCost k σ c d = controlMinCost k σ) :
    (∀ᵐ u ∂stdGauss, a ((σ:ℝ)*u) = c ((σ:ℝ)*u)) ∧ b =ᵐ[volume] d := by
  refine unique_of_decoderCollapse hk hs ?_ ha hc hab hcd
  intro y ε he N
  obtain ⟨p,hp,ht⟩ := h y ε he N
  exact ⟨p,hp,(decoderTest_iff k σ y ε p).mp ht⟩

end Witsenhausen.Numeric

