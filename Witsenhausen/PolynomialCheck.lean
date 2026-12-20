module
public import Witsenhausen.CostPolynomial
public import Witsenhausen.ConvolutionBounds
public import Witsenhausen.ConvolutionFactor
public import Witsenhausen.PackedProduct
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
open Packed


def coeffAt (i r : ℕ) := conv (src (srcAt i) r) (lift (decAt i r))
def full (i j : ℕ) := coeffAt i 0 j - 2 * coeffAt i 1 j + coeffAt i 2 j

theorem decoder_eq' (i : ℕ) : decAt i = Packed.decoderNum (7+i) := by
  funext r
  rw [decAt,IntegerMix.decoderAt,IntegerMix.indexAt_eq,IntegerMix.decoderShift_eq]

theorem poly_eq (i r : ℕ) :
    poly i r ≡ encode base (coeffAt i r) 400 [ZMOD base^401] := by
  change fastCode (src (srcAt i) r) 400 * fastCode (lift (decAt i r)) 400 ≡ _ [ZMOD base^401]
  rw [fastCode_eq,fastCode_eq]
  exact product_code base (src (srcAt i) r) (lift (decAt i r)) 400

theorem combined_eq (i : ℕ) :
    combined i ≡ encode base (full i) 400 [ZMOD base^401] := by
  have h := ((poly_eq i 0).sub ((poly_eq i 1).mul_left 2)).add (poly_eq i 2)
  have hz (x y z : ℤ) : x - 2*y + z = x + (-2)*y + z := by ring
  simp only [combined,encode,full,hz,code_add,code_scale] at h ⊢
  exact h

def cap : ℤ := (Nat.factorial 400:ℤ) * (2:ℤ)^36000 * ((Nat.factorial 400:ℤ) * (2:ℤ)^8000)

theorem term_le (i r m l : ℕ) (hi : i < 7) (hr : r < 3) (hm : m ≤ 400) :
    |src (srcAt i) r l * lift (decAt i r) m| ≤ cap := by
  have fac (n : ℕ) : |((Nat.factorial 400 / n.factorial : ℕ):ℤ)| ≤ (Nat.factorial 400:ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.div_le_self _ _
  unfold cap src
  rw [decoder_eq']
  split
  · rename_i h
    unfold lift
    rw [abs_mul,abs_mul,abs_mul]
    exact mul_le_mul
      (mul_le_mul (fac _) (source_bound i _ hi (by omega)) (by positivity) (by positivity))
      (mul_le_mul (fac _) (decoder_bound _ _ _ (by omega) hr (by omega))
        (by positivity) (by positivity)) (by positivity) (by positivity)
  · rw [zero_mul,abs_zero]; positivity

theorem coeff_le (i r j : ℕ) (hi : i < 7) (hr : r < 3) (hj : j ≤ 400) :
    |coeffAt i r j| ≤ 401 * cap := by
  unfold coeffAt conv
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.range (j+1))
    (fun l _ => term_le i r (j-l) l hi hr (by omega))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by omega) (by unfold cap; positivity))

theorem full_small (i j : ℕ) (hi : i < 7) (hj : j ≤ 400) : |full i j| < half := by
  have h (r : ℕ) (hr : r < 3) := coeff_le i r j hi hr hj
  have hl : 401*cap + 2*(401*cap) + 401*cap < half := by decide +kernel
  unfold full
  refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add
    ((abs_sub _ _).trans (add_le_add (h 0 (by decide)) ?_)) (h 2 (by decide))) hl)
  rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (h 1 (by decide)) (by decide)

theorem coefficient_eq (i n : ℕ) (hi : i < 7) (hn : n ≤ 200) :
    coefficient (correct (combined i)) n = IntegerMix.row (srcAt i) (decAt i) n := by
  rw [coefficient,lookup_eq (full i) _ (combined_eq i) (fun j => full_small i j hi) _ (by omega),
    row_eq _ _ _ hn]
  rfl

theorem accumulate_eq (i n : ℕ) (hi : i < 7) (hn : n ≤ 200) :
    accumulate (correct (combined i)) n = IntegerMix.partialSum (srcAt i) (decAt i) n := by
  induction n with
  | zero => exact coefficient_eq _ _ hi hn
  | succ n ih =>
    rw [accumulate,IntegerMix.partialSum,coefficient_eq _ _ hi hn,ih (by omega)]

theorem rowCheck_eq (i : ℕ) (hi : i < 7) :
    IntegerMix.checkPart i (IntegerMix.goal i) = rowCheck i := by
  rw [IntegerMix.checkWith_eq _ hi _ (SourcePack.extract_eq i hi),IntegerMix.checkWith,
    rowCheck,accumulate_eq i _ hi le_rfl,decoder_eq']
  rfl

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
