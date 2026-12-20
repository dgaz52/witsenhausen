module
public import Witsenhausen.IntegerMix
public import Witsenhausen.SourceCache
public import Witsenhausen.PackedDecoder

@[expose] public section

/-! Common-denominator contraction for each of the seven positive
source intervals. The independent integer comparisons use units of
10^(-22). The sign of a numerator need not be known in advance. -/
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix

def cachedDecoder (i : ℕ) :=
  let coeff := memo 408 Packed.multiplier
  let blocks := memo 3 fun r =>
    memo (3*r+1) fun k => (Packed.block i r k 1,Packed.block i r k (-1))
  fun r m => Packed.sumZ (fun k =>
    let p := m+k+1
    let z := blocks r k
    (Packed.read z.1 p - Packed.read z.2 p) * (coeff p:ℤ)) (3*r+1)

theorem cachedDecoder_eq (i : ℕ) : cachedDecoder i = Packed.decoderNum i := by
  simp only [cachedDecoder,memo_eq]
  rfl

def numerator (i : ℕ) : ℤ := contraction (Ladder.sourceNumerators i) (cachedDecoder (7+i))

def kernelNum (i : ℕ) : ℤ := combine (Ladder.sourceNumerators i) (Packed.decoderNum (7+i))

def divisor (i : ℕ) := denominator (Ladder.sourceDen i) Packed.decoderDen

theorem numerator_eq (i : ℕ) : numerator i = kernelNum i := by
  simp only [numerator,contraction,memo_eq,cachedDecoder_eq,kernelNum]

theorem divisor_pos (i : ℕ) (hi : i < 7) : 0 < divisor i := by
  apply denominator_pos
  · have hd := Ladder.den_pos Ladder.dS 200 (by unfold Ladder.dS Effort.S; positivity)
    have hb := Ladder.base_pos i hi
    unfold Ladder.sourceDen Effort.S
    positivity
  · unfold Packed.decoderDen
    positivity

theorem cost_eq (i : ℕ) (hi : i < 7) :
    shortCost (7+i) = (kernelNum i:ℚ)/divisor i := by
  rw [← shortCost_eq]
  exact combine_eq _ _ _ _ _ _ (Ladder.source_eq i hi) (Packed.decoder_eq (7+i) (by omega))

def checkPart (i : ℕ) (u : ℤ) : Bool :=
  decide (kernelNum i * 10^22 ≤ u * divisor i)

theorem part_le (i : ℕ) (hi : i < 7) (u : ℤ) (hu : checkPart i u = true) :
    (shortCost (7+i):ℝ) ≤ u/10^22 := by
  have h : kernelNum i * 10^22 ≤ u * divisor i := of_decide_eq_true hu
  rw [cost_eq i hi]
  push_cast
  rw [div_le_div_iff₀ (by exact_mod_cast divisor_pos i hi) (by norm_num)]
  exact_mod_cast h

def checkTotal (u : ℕ → ℤ) :=
  decide (13483541076556754018*100 + 2*Packed.sumZ u 7 ≤ 166922310114*10^10)

theorem upper_of_checks (u : ℕ → ℤ) (hu : ∀ i < 7, checkPart i (u i) = true)
    (ht : checkTotal u = true) :
    controlMinCost (1/25) 5 < 0.166922310114 := by
  have h : 13483541076556754018*100 + 2*Packed.sumZ u 7 ≤ 166922310114*10^10 :=
    of_decide_eq_true ht
  rw [Packed.sumZ_eq] at h
  have h' := Int.cast_le (R:=ℝ) |>.mpr h
  push_cast at h'
  have hp := Finset.sum_le_sum (s:=Finset.range 7)
    (fun i hi => part_le i (Finset.mem_range.mp hi) (u i) (hu i (Finset.mem_range.mp hi)))
  rw [← Finset.sum_div] at hp
  apply short_upper.trans_le
  unfold remainder
  push_cast
  norm_num at h' ⊢
  linarith only [hp,h']

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
