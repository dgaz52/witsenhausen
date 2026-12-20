module
public import Witsenhausen.ShiftDecoder
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
open Ladder

/- Normalize the natural index before evaluating a moment. The same
moment can occur at several different offsets in adjacent quartics. -/
def indexAt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | n+1 => f (n+1)

theorem indexAt_eq (f : ℕ → ℤ) : indexAt f = f := by
  funext n
  cases n <;> rfl

def jump (i : ℕ) (f : ℕ → ℤ) (k : ℕ) :=
  residualCoeff i 0 * f k + residualCoeff i 1 * f (k+1) +
  residualCoeff i 2 * f (k+2) + residualCoeff i 3 * f (k+3) +
  residualCoeff i 4 * f (k+4)

def stage (i : ℕ) : ℕ → ℕ → ℤ
  | 0 => indexAt (raw i)
  | n+1 => indexAt (jump i (stage i n))

theorem stage_eq (i l k : ℕ) (h : k+4*l ≤ 244) : entry i l k = stage i l k := by
  induction l generalizing k with
  | zero =>
    have hk : k < 245 := by omega
    simp [entry,layer,hk,stage,indexAt_eq]
  | succ l ih =>
    have ht : k < 245-4*(l+1) := by omega
    have he : entry i (l+1) k = ∑ j ∈ Finset.range 5,
        residualCoeff i j * entry i l (k+j) := by
      unfold entry
      rw [layer]
      simp [ht]
    rw [he,stage,indexAt_eq,jump]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero]
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def sourceAt (i : ℕ) := indexAt fun l => stage i l 0
def decoderAt (i r : ℕ) := indexAt (decoderShift i r)

def indexed (i : ℕ) :=
  decide (combine (scaled i (sourceAt i)) (decoderAt (7+i)) * 10^22 ≤ goal i * divisor i)

theorem indexed_eq (i : ℕ) (hi : i < 7) : checkPart i (goal i) = indexed i := by
  have he (l : ℕ) (hl : l < 62) : entry i l 0 = sourceAt i l := by
    rw [sourceAt,indexAt_eq]
    exact stage_eq _ _ _ (by omega)
  have hd : decoderAt (7+i) = Packed.decoderNum (7+i) := by
    funext r
    rw [decoderAt,indexAt_eq,decoderShift_eq]
  rw [checkWith_eq _ hi _ he,checkWith,indexed,hd]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
