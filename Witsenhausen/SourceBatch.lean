module
public import Witsenhausen.StreamingSource
public import Witsenhausen.ListedDecoder
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open IntegerMix

def indexedSource (i : ℕ) := indexAt (scaled i (extract i))

def joint (i : ℕ) :=
  decide (combine (indexedSource i) (decoderAt (7+i)) * 10^22 ≤ goal i * divisor i)

theorem joint_eq (i : ℕ) (hi : i < 7) : checkPart i (goal i) = joint i := by
  have hd : decoderAt (7+i) = Packed.decoderNum (7+i) := by
    funext r
    rw [decoderAt,indexAt_eq,decoderShift_eq]
  rw [checkWith_eq _ hi _ (extract_eq i hi),checkWith,joint,hd,indexedSource,indexAt_eq]

theorem tabulated_eq (i : ℕ) (hi : i < 7) :
    checkPart i (goal i) = listCheck (scaled i (extract i)) i (goal i) := by
  rw [checkWith_eq _ hi _ (extract_eq i hi),checkWith,listCheck_eq,shiftCheck,decoderShift_eq]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
