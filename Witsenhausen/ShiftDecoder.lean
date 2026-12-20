module
public import Witsenhausen.UpperChecks
public import Witsenhausen.SourceList
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
open Packed

def shiftRead (p : ℤ) (k : ℕ) :=
  ((p + bias * powers 1) >>> (3600*(407-k))) % radix - bias

theorem shiftRead_eq (p : ℤ) (k : ℕ) : shiftRead p k = read p k := by
  rw [shiftRead,Packed.read,Int.shiftRight_eq_div_pow,pow_mul]
  rfl

def deltaShift (i r k m : ℕ) :=
  shiftRead (block i r k 1) m - shiftRead (block i r k (-1)) m

def decoderShift (i r m : ℕ) :=
  sumZ (fun k => deltaShift i r k (m+k+1) * (multiplier (m+k+1):ℤ)) (3*r+1)

theorem decoderShift_eq (i : ℕ) : decoderShift i = decoderNum i := by
  funext r m
  simp only [decoderShift,deltaShift,shiftRead_eq,decoderNum,delta]

def shiftCheck (E : ℕ → ℤ) (i : ℕ) (u : ℤ) :=
  decide (combine E (decoderShift (7+i)) * 10^22 ≤ u * divisor i)

theorem shiftCheck_eq (i : ℕ) (u : ℤ) :
    shiftCheck (Ladder.sourceNumerators i) i u = checkPart i u := by
  rw [shiftCheck,decoderShift_eq]
  rfl

theorem rapid_eq (i : ℕ) (hi : i < 7) :
    checkPart i (goal i) = shiftCheck (scaled i (Ladder.fast i)) i (goal i) := by
  rw [checkWith_eq i hi (Ladder.fast i) (Ladder.fast_eq i),checkWith,shiftCheck,decoderShift_eq]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
