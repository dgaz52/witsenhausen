module
public import Witsenhausen.SourceBatch
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open IntegerMix

def matchesAt (f g : ℕ → ℤ) : ℕ → Bool
  | 0 => true
  | n+1 => (f n == g n) && matchesAt f g n

theorem matchesAt_eq {f g : ℕ → ℤ} {n : ℕ} (h : matchesAt f g n = true)
    (k : ℕ) (hk : k < n) : f k = g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [matchesAt,Bool.and_eq_true,beq_iff_eq] at h
    by_cases hkn : k = n
    · exact hkn.symm ▸ h.1
    · exact ih h.2 (by omega)

def batch (i : ℕ) (F : ℕ → ℤ) :=
  decide (combine (indexAt (scaled i F)) (decoderAt (7+i)) * 10^22 ≤ goal i * divisor i)

theorem batch_eq (i : ℕ) (hi : i < 7) (F : ℕ → ℤ) (h : matchesAt (extract i) F 62 = true) :
    checkPart i (goal i) = batch i F := by
  have he (l : ℕ) (hl : l < 62) : Ladder.entry i l 0 = F l :=
    (extract_eq i hi l hl).trans (matchesAt_eq h l hl)
  have hd : decoderAt (7+i) = Packed.decoderNum (7+i) := by
    funext r
    rw [decoderAt,indexAt_eq,decoderShift_eq]
  rw [checkWith_eq _ hi _ he,checkWith,batch,hd,indexAt_eq]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
