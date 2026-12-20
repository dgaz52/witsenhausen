module
public import Witsenhausen.SourceBits
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution

/-! Uniform size bounds for the two integer coefficient vectors. -/

private theorem base_bound (i : ℕ) (hi : i < 7) :
    |(Ladder.base i:ℤ)| ≤ (2:ℤ)^160 := by
  interval_cases i <;> decide +kernel

theorem source_bound (i l : ℕ) (hi : i < 7) (hl : l < 62) :
    |IntegerMix.scaled i (SourcePack.extract i) l| ≤ (2:ℤ)^36000 := by
  have h : |SourcePack.extract i l| ≤ (2:ℤ)^(25000+163*l) := by
    rw [← SourcePack.extract_eq i hi l hl,← SourcePack.values_eq i l 0 (by omega)]
    exact SourcePack.values_bound i hi l 0
  have hc : |(398942280401433:ℤ)| ≤ (2:ℤ)^50 := by decide
  rw [IntegerMix.scaled,abs_mul,abs_mul,abs_pow]
  refine (mul_le_mul (mul_le_mul hc h (abs_nonneg _) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (base_bound i hi) _) (by positivity)
    (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

set_option maxRecDepth 4000 in
private theorem decoder_size :
    100 * (11:ℕ)^400 * 41000^2 * Packed.decoderDen ≤ 2^8000 := by decide +kernel

theorem decoder_bound (i r m : ℕ) (hi : i < 14) (hr : r < 3) (hm : m < 401) :
    |Packed.decoderNum i r m| ≤ (2:ℤ)^8000 := by
  have hb := Dense.decoder_bound i r m hi
  have hd : 0 < (Packed.decoderDen:ℝ) := by
    unfold Packed.decoderDen
    positivity
  rw [Packed.decoder_eq i hi r hr m hm,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_natCast,abs_div,abs_of_pos hd,div_le_iff₀ hd] at hb
  have hv : (10.1:ℝ)^m ≤ 11^400 :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (10.1:ℝ) ≤ 11) m).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hw : (41000:ℝ)^r ≤ 41000^2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := (Nat.cast_le (α := ℝ)).mpr decoder_size
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs,Int.cast_pow,Int.cast_ofNat]
  exact hb.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 100))
      hw (by positivity) (by positivity)) hd.le).trans h)

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
