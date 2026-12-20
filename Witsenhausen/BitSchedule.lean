module

public import Witsenhausen.CostScale
public import Witsenhausen.ScoreGrowth
public import Witsenhausen.BitPrimitives

@[expose] public section


namespace Witsenhausen.Numeric
open RationalTables

def integerTest (k σ : ℚ) (p : ℕ) (s : ℕ → Bool) : Bool :=
  if p = 0 then true else
    ScoreBits.passTag (params k σ p) k σ p ((adaptiveStage k σ p).rect s)

theorem integerTest_eq (k σ : ℚ) :
    integerTest k σ = passes (adaptiveStage k σ) := by
  funext p s
  unfold integerTest passes
  split
  · rfl
  · exact ScoreBits.pass_tag _ _ _ _ _

def counted (k σ : ℚ) (p : ℕ) : Answer × ℕ :=
  let a := adaptiveStage k σ
  let z := params k σ p
  let L := maxH (horizon a) p
  let scan := Search.search L p (integerTest k σ)
  let index := if scan.1 < 2^L then scan.1 else 0
  let r := (a p).rect (natToBits L index)
  (⟨value (a p).data, z.B, z.H, z.R, (a p).m, (a p).l, r,
    List.ofFn fun i => mid z.T (policy (a p).data r i)⟩, scan.2)

private theorem scan_agrees (test : ℕ → Bool) (start n : ℕ) :
    (if (Search.scan test start n).1 < start+n then (Search.scan test start n).1 else 0)
      = (scanPrefix test start n).getD 0 := by
  induction n generalizing start with
  | zero => simp [Search.scan, scanPrefix]
  | succ n ih =>
    rw [Search.scan, scanPrefix]
    split
    · simp
    · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (start+1)

theorem counted_eq (k σ : ℚ) (p : ℕ) : (counted k σ p).1 = solve k σ p := by
  unfold counted solve solveTables selectRect selectBits prefixSearch prefixIndex Search.search
  rw [integerTest_eq]
  dsimp only
  rw [show ∀ (f : ℕ → Bool) (n : ℕ),
        (if (Search.scan f 0 n).1 < n then (Search.scan f 0 n).1 else 0) =
        (scanPrefix f 0 n).getD 0 from fun f n => by simpa using scan_agrees f 0 n]

theorem visits_bound (k σ : ℚ) (p : ℕ) :
    (counted k σ p).2 ≤ 2^prefixLength k σ p := by
  rw [prefixLength_eq k σ p (adaptiveStage k σ) (fun _ => rfl) (fun _ => rfl)]
  exact Search.search_count _ _ _
end Witsenhausen.Numeric
