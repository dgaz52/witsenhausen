module
public import Witsenhausen.IndexedMoments
@[expose] public section

/-! Store both endpoints of a decoder bin as one signed difference.
This requires a bound for the difference before extracting a digit.
Skip bins outside the window without adding a zero to a large integer. -/
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
open Packed

def intIndex (f : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

theorem intIndex_eq (f : ℤ → ℤ) : intIndex f = f := by
  funext x
  cases x <;> rfl

def selected (i : ℕ) (f : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let s := selected i f n
    let j := (n:ℤ)-400
    if |offset i j| ≤ 160 then s + f j else s

theorem selected_eq (i : ℕ) (f : ℤ → ℤ) (n : ℕ) :
    selected i f n = sumZ (fun n =>
      let j := (n:ℤ)-400
      if |offset i j| ≤ 160 then f j else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selected,sumZ,ih]
    dsimp only
    split <;> simp

def signed (i r k : ℕ) :=
  selected i (fun j =>
    let t := offset i j
    (Packed.row i j).coeff r k * (intIndex powers (t+1) - intIndex powers (t-1))) 800

theorem signed_eq (i r k : ℕ) :
    signed i r k = block i r k 1 - block i r k (-1) := by
  unfold signed
  rw [selected_eq,intIndex_eq]
  unfold block sumBins
  simp only [sumZ_eq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp [sub_eq_add_neg,mul_add]

private theorem endpoint_code (i r k : ℕ) (a : ℤ) (hi : i < 14) (ha : |a| ≤ 1) :
    block i r k a = code radix
      (fun p => ∑ j ∈ selectedBins i, (Packed.row i j).coeff r k * (offset i j+a)^p) 407 := by
  rw [block,sumBins_eq i hi,code_sum radix
    (selectedBins i) (fun j p => (Packed.row i j).coeff r k * (offset i j+a)^p)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [powers_eq _ ((abs_add_le _ _).trans ((add_le_add (offset_bound i hi j hj) ha).trans
    (by decide))),code_scale]

private theorem code_sub (B : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    code B (fun i => f i - g i) n = code B f n - code B g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Packed.code,ih]; ring

private theorem endpoint_bound (i r k : ℕ) (a : ℤ) (hi : i < 14) (hr : r ≤ 2)
    (hk : k ≤ 6) (ha : |a| ≤ 1) (p : ℕ) (hp : p ≤ 407) :
    |∑ j ∈ selectedBins i, (Packed.row i j).coeff r k * (offset i j+a)^p| ≤
      1600 * (2^420*(161:ℤ)^407) := by
  have h (j : ℤ) (hj : j ∈ selectedBins i) :
      |(Packed.row i j).coeff r k * (offset i j+a)^p| ≤ 2^420*(161:ℤ)^407 := by
    have ht : |offset i j+a| ≤ 161 :=
      (abs_add_le _ _).trans ((add_le_add (offset_bound i hi j hj) ha).trans (by decide))
    rw [abs_mul,abs_pow]
    exact mul_le_mul (coeff_bound _ (row_small i hi j hj) r k hr hk)
      ((pow_le_pow_left₀ (abs_nonneg _) ht p).trans
        (pow_le_pow_right₀ (by decide) hp)) (by positivity) (by positivity)
  have hc : (selectedBins i).card ≤ 1600 :=
    (Finset.card_filter_le _ _).trans (bin_count.le.trans (by decide))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem signed_read (i r k p : ℕ) (hi : i < 14) (hr : r ≤ 2) (hk : k ≤ 6) (hp : p ≤ 407) :
    shiftRead (signed i r k) p = delta i r k p := by
  rw [shiftRead_eq,signed_eq,endpoint_code _ _ _ _ hi (by decide),
    endpoint_code _ _ _ _ hi (by decide),← code_sub]
  rw [read_code _ _ p hp,delta,read_block _ _ _ _ _ hi hr hk hp (by decide),
    read_block _ _ _ _ _ hi hr hk hp (by decide)]
  intro m hm
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans_lt
  rw [abs_neg]
  exact (add_le_add (endpoint_bound i r k 1 hi hr hk (by decide) m hm)
    (endpoint_bound i r k (-1) hi hr hk (by decide) m hm)).trans_lt (by decide +kernel)

/-- Use one signed extraction for every requested decoder moment.
Inputs beyond the established digit ranges retain the specification. -/
def decoderSingle (i r m : ℕ) :=
  if i < 14 ∧ r ≤ 2 ∧ m ≤ 400 then
    sumZ (fun k => shiftRead (signed i r k) (m+k+1) * (multiplier (m+k+1):ℤ)) (3*r+1)
  else decoderShift i r m

theorem decoderSingle_eq (i : ℕ) : decoderSingle i = decoderShift i := by
  funext r m
  unfold decoderSingle
  split
  · rename_i h
    rw [decoderShift_eq,decoderNum,sumZ_eq,sumZ_eq]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [signed_read i r k _ h.1 h.2.1 (by omega) (by omega)]
  · rfl

def singleAt (i r : ℕ) := indexAt (decoderSingle i r)

def singleCheck (i : ℕ) :=
  decide (combine (scaled i (sourceAt i)) (singleAt (7+i)) * 10^22 ≤ goal i * divisor i)

theorem singleCheck_eq (i : ℕ) (hi : i < 7) : checkPart i (goal i) = singleCheck i := by
  have he : singleAt (7+i) = decoderAt (7+i) := by
    funext r
    rw [singleAt,decoderAt,decoderSingle_eq]
  rw [indexed_eq i hi,singleCheck,he]
  rfl

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
