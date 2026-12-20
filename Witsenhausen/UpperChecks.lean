module
public import Witsenhausen.UpperContraction
@[expose] public section

/-! Separate the seven independent integer checks from the proof that
their chosen ceilings suffice. The source recurrence can be replaced
by any evaluator with proved equality on the 62 requested orders. -/
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix

def goal : ℕ → ℤ
  | 0 => 69332803918047861403
  | 1 => 79743121397995219446
  | 2 => 11119050622451660718
  | 3 => 238993984267483696
  | 4 => 526703607937732
  | 5 => 72858657385
  | 6 => 52222570
  | _ => 0

theorem total_ok : checkTotal goal = true := by decide +kernel

def scaled (i : ℕ) (F : ℕ → ℤ) :=
  fun l : ℕ => 398942280401433 * F l * ((Ladder.base i:ℤ)^(61-l))

def checkWith (i : ℕ) (F : ℕ → ℤ) :=
  decide (combine (scaled i F) (Packed.decoderNum (7+i)) * 10^22 ≤ goal i * divisor i)

theorem checkWith_eq (i : ℕ) (hi : i < 7) (F : ℕ → ℤ)
    (hF : ∀ l < 62, Ladder.entry i l 0 = F l) :
    checkPart i (goal i) = checkWith i F := by
  have hs (l : ℕ) (hl : l < 62) : encoderMoment (7+i) l =
      (scaled i F l:ℚ)/Ladder.sourceDen i := by
    rw [Ladder.source_eq i hi l hl]
    dsimp only [Ladder.sourceNumerators,scaled]
    rw [(Ladder.sweep_spec i 61).2.2 l (by omega),hF l hl]
  have he : shortCost (7+i) = (combine (scaled i F) (Packed.decoderNum (7+i)):ℚ)/divisor i := by
    rw [← shortCost_eq]
    exact combine_eq _ _ _ _ _ _ hs (Packed.decoder_eq (7+i) (by omega))
  have hz := (cost_eq i hi).symm.trans he
  have hp : (divisor i:ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast divisor_pos i hi)
  have hnum : kernelNum i = combine (scaled i F) (Packed.decoderNum (7+i)) := by
    exact_mod_cast (div_left_inj₀ hp).mp hz
  rw [checkPart,hnum]
  rfl

theorem finish_upper
    (h0 : checkPart 0 (goal 0) = true) (h1 : checkPart 1 (goal 1) = true)
    (h2 : checkPart 2 (goal 2) = true) (h3 : checkPart 3 (goal 3) = true)
    (h4 : checkPart 4 (goal 4) = true) (h5 : checkPart 5 (goal 5) = true)
    (h6 : checkPart 6 (goal 6) = true) :
    controlMinCost (1/25) 5 < 0.166922310114 := by
  apply upper_of_checks goal _ total_ok
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
