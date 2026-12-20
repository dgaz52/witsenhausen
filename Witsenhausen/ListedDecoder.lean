module
public import Witsenhausen.ShiftDecoder
@[expose] public section

/-! Tabulate the shared moments using short lists. Indices such as
2*n-l that denote the same integer retrieve the same table entry.
The decoder table has 26 groups of 16 moments for each residual power.
Lookup outside the tabulated range falls back to the exact function. -/
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix

def tab {α : Type} (n : ℕ) (f : ℕ → α) :=
  let t := (List.range n).map f
  fun i => t[i]?.getD (f i)

theorem tab_eq {α : Type} (n : ℕ) (f : ℕ → α) : tab n f = f := by
  funext i
  by_cases h : i < n
  · simp [tab,h]
  · simp [tab,h]

def grouped (n : ℕ) (f : ℕ → ℤ) :=
  let t := tab n fun i => tab 16 fun j => f (16*i+j)
  fun k => t (k/16) (k%16)

theorem grouped_eq (n : ℕ) (f : ℕ → ℤ) : grouped n f = f := by
  funext k
  simp only [grouped,tab_eq,Nat.div_add_mod]

def decoderList (i : ℕ) :=
  tab 3 fun r => grouped 26 (decoderShift i r)

theorem decoderList_eq (i : ℕ) : decoderList i = decoderShift i := by
  simp only [decoderList,tab_eq,grouped_eq]

def listCheck (E : ℕ → ℤ) (i : ℕ) (u : ℤ) :=
  decide (combine (grouped 4 E) (decoderList (7+i)) * 10^22 ≤ u * divisor i)

theorem listCheck_eq (E : ℕ → ℤ) (i : ℕ) (u : ℤ) :
    listCheck E i u = shiftCheck E i u := by
  rw [listCheck,grouped_eq,decoderList_eq]
  rfl

def listed (i : ℕ) := listCheck (scaled i (Ladder.fast i)) i (goal i)

theorem listed_eq (i : ℕ) (hi : i < 7) : checkPart i (goal i) = listed i := by
  rw [listed,listCheck_eq,rapid_eq i hi]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
