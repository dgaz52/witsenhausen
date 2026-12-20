module
public import Witsenhausen.MomentBounds
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense

/-! Source-order truncation of the separated sum. The degree in the
decoder variable is unchanged. Bounding the omitted terms by a binomial
expansion at radius four avoids evaluating high source moments. -/

def pairing (E : ℕ → ℚ) (D : ℕ → ℕ → ℚ) (l m : ℕ) :=
  (E (l+2)*D 0 m + (-2)*(E (l+1)*D 1 m)) + E l*D 2 m

def shortMix (E : ℕ → ℚ) (D : ℕ → ℕ → ℚ) :=
  ∑ n ∈ Finset.range 201, ∑ l ∈ Finset.range (2*n+1),
    if l < 60 then factor n l * pairing E D l (2*n-l) else 0

private theorem pairing_bound (i l m : ℕ) (hi : i < 14) :
    |(pairing (encoderMoment i) (decoderMoment i) l m:ℝ)| ≤
      (2*10^13:ℝ)*(3/16)^l*10.1^m := by
  have he (j : ℕ) : |(encoderMoment i (l+j):ℝ)| ≤ 80*(3/16:ℝ)^l := by
    apply (encoder_bound i (l+j) hi).trans
    rw [pow_add,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  unfold pairing
  push_cast
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h (j r : ℕ) := mul_le_mul (he j) (decoder_bound i r m hi) (abs_nonneg _) (by positivity)
  refine (add_le_add (add_le_add (h 2 0) (mul_le_mul_of_nonneg_left (h 1 1)
    (by norm_num : (0:ℝ) ≤ 2))) (h 0 2)).trans ?_
  ring_nf
  gcongr
  norm_num

private theorem factor_bound (n l : ℕ) : |(factor n l:ℝ)| ≤
    ((1/2:ℝ)^n / n.factorial)*((2*n).choose l:ℝ) := by
  unfold factor
  push_cast
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 398942280401433/10^15),
    abs_div,abs_pow,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2*n).choose l:ℝ)),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (n.factorial:ℝ)),
    abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]
  rw [show -(-1/2:ℝ) = 1/2 by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (by norm_num)) (by positivity)

private theorem tail_term (i n l : ℕ) (hi : i < 14) :
    let p := factor n l * pairing (encoderMoment i) (decoderMoment i) l (2*n-l)
    |((p - if l < 60 then p else 0:ℚ):ℝ)| ≤
      ((2*10^13:ℝ)*(3/64)^60) * ((1/2)^n / n.factorial) *
        (4^l * 10.1^(2*n-l) * ((2*n).choose l:ℝ)) := by
  intro p
  by_cases hl : l < 60
  · rw [ite_eq_left hl,sub_self,Rat.cast_zero,abs_zero]
    positivity
  rw [ite_eq_right hl,sub_zero]
  unfold p
  rw [Rat.cast_mul,abs_mul]
  have hp : (3/16:ℝ)^l ≤ (3/64)^60 * 4^l := by
    rw [show (3/16:ℝ) = 3/64*4 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (by omega)) (by positivity)
  apply (mul_le_mul (factor_bound n l) (pairing_bound i l (2*n-l) hi)
    (abs_nonneg _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity :
      (0:ℝ) ≤ 2*10^13)) (by positivity : (0:ℝ) ≤ 10.1^(2*n-l))) (by positivity)).trans
  exact le_of_eq (by ring)

private theorem majorant :
    (∑ n ∈ Finset.range 201, ∑ l ∈ Finset.range (2*n+1),
      ((2*10^13:ℝ)*(3/64)^60) * ((1/2)^n / n.factorial) *
        (4^l * 10.1^(2*n-l) * ((2*n).choose l:ℝ))) ≤ 1/10^18 := by
  have h (n : ℕ) :
      (∑ l ∈ Finset.range (2*n+1), ((2*10^13:ℝ)*(3/64)^60) * ((1/2)^n / n.factorial) *
        (4^l * 10.1^(2*n-l) * ((2*n).choose l:ℝ))) =
      ((2*10^13:ℝ)*(3/64)^60) * ((((4+10.1)^2)/2)^n/n.factorial) := by
    rw [← Finset.mul_sum,← add_pow,pow_mul,show ((4+10.1:ℝ)^2/2) =
      (1/2)*(4+10.1)^2 by ring,mul_pow]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  have he : Real.exp (((4+10.1)^2)/2) ≤ (3:ℝ)^100 := by
    refine (Real.exp_le_exp.mpr (show ((4+10.1:ℝ)^2)/2 ≤ (100:ℕ)*1 by norm_num)).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  refine (mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg (by norm_num :
    (0:ℝ) ≤ ((4+10.1)^2)/2) 201).trans he) (by positivity)).trans ?_
  norm_num

theorem truncation (i : ℕ) (hi : i < 14) :
    |(mix (encoderMoment i) (decoderMoment i):ℝ) -
      (shortMix (encoderMoment i) (decoderMoment i):ℝ)| ≤ 1/10^18 := by
  rw [← Rat.cast_sub]
  unfold mix shortMix
  rw [← Finset.sum_sub_distrib,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) majorant
  rw [← Finset.sum_sub_distrib,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun l _ => tail_term i n l hi

def shortSource (i : ℕ) : Array ℚ :=
  let z := add [center i/16] (scale (-1) (state i))
  (momentRows (source (input i)) z 62).toArray

theorem shortSource_eq (i l : ℕ) (hl : l < 62) :
    encoderMoment i l = readSource i (shortSource i) l := by
  unfold encoderMoment readSource shortSource
  dsimp only
  rw [List.getElem?_toArray]
  apply momentRows_spec _ _ _ _ (source_eq _) _ _ _ hl
  intro t
  simp only [value_add,value_scale,value,mul_zero,add_zero,state_eq,map_sub,
    ev_C,shift]
  push_cast
  ring

def shortCost (i : ℕ) : ℚ :=
  let E := shortSource i
  let D := decoderTable i
  shortMix (readSource i E) (readDecoder D)

theorem shortCost_eq (i : ℕ) :
    shortMix (encoderMoment i) (decoderMoment i) = shortCost i := by
  unfold shortCost shortMix
  dsimp only
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mem_range] at hn
  split
  next h =>
    unfold pairing
    rw [shortSource_eq i (l+2) (by omega),shortSource_eq i (l+1) (by omega),
      shortSource_eq i l (by omega)]
    rw [readDecoder_eq i 0 _ (by decide) (by omega),readDecoder_eq i 1 _ (by decide) (by omega),
      readDecoder_eq i 2 _ (by decide) (by omega)]
    rw [decoderMoment_closed i 0 _ (by decide),decoderMoment_closed i 1 _ (by decide),
      decoderMoment_closed i 2 _ (by decide)]
  rfl

theorem shortCost_error (i : ℕ) (hi : i < 14) :
    |(secondCost i:ℝ)-(shortCost i:ℝ)| ≤ 1/10^18 := by
  rw [← secondCost_eq,← shortCost_eq]
  exact truncation i hi

def remainder := 2 * ∑ i ∈ Finset.range 7, shortCost (7+i)

theorem short_upper :
    controlMinCost (1/25) 5 < (13483541076556754018/10^20 : ℝ) + (remainder:ℝ) := by
  have h (i : ℕ) (hi : i ∈ Finset.range 7) :
      (secondCost (7+i):ℝ) ≤ shortCost (7+i) + (1/10^18:ℝ) := by
    rw [Finset.mem_range] at hi
    linarith [(abs_le.mp (shortCost_error (7+i) (by omega))).2]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  apply Effort.remaining_bound.trans_le
  unfold remainder
  push_cast at hs ⊢
  linarith

end Witsenhausen.UpperCertificate.RationalIntegration.Dense
