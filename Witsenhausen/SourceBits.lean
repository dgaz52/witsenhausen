module
public import Witsenhausen.SourceConvolution
public import Witsenhausen.PackedBound
public import Witsenhausen.SourceDigit
public import Witsenhausen.SignedBlock
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open Ladder

theorem values_bound (i : ℕ) (hi : i < 7) (l k : ℕ) :
    |values i l k| ≤ (2:ℤ)^(25000+163*l) := by
  induction l generalizing k with
  | zero =>
    rw [values,Nat.mul_zero,Nat.add_zero]
    dsimp only
    split
    · exact raw_bound i k hi (by assumption)
    · rw [abs_zero]; positivity
  | succ l ih =>
    let b := (2:ℤ)^160 * 2^(25000+163*l)
    have h (j : ℕ) (hj : j < 5) : |residualCoeff i j * values i l (k+j)| ≤ b := by
      rw [abs_mul]
      exact mul_le_mul (coeff_bound i j hi hj) (ih _) (abs_nonneg _) (by positivity)
    have ub : 5*b ≤ (2:ℤ)^(25000+163*(l+1)) := by
      rw [show 25000+163*(l+1) = 3+(160+(25000+163*l)) by omega,pow_add, pow_add _ 160]
      exact mul_le_mul_of_nonneg_right (by decide : (5:ℤ) ≤ 2^3) (by positivity)
    rw [values,IntegerMix.jump]
    apply le_trans _ ub
    have hb : b+b+b+b+b = 5*b := by ring
    rw [← hb]
    have step {x y a c : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ c) : |x+y| ≤ a+c :=
      (abs_add_le _ _).trans (add_le_add hx hy)
    exact step (step (step (step (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide)))
      (h 3 (by decide))) (h 4 (by decide))
    
theorem values_small (i : ℕ) (hi : i < 7) (l : ℕ) (hl : l < 62) (k : ℕ) :
    |values i l k| < (2:ℤ)^35999 :=
  (values_bound i hi l k).trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

def extract (i : ℕ) := IntegerMix.indexAt fun l => headDigit (packed R i l)

theorem extract_eq (i : ℕ) (hi : i < 7) (l : ℕ) (hl : l < 62) :
    entry i l 0 = extract i l := by
  rw [extract,IntegerMix.indexAt_eq]
  exact (values_eq _ _ _ (by omega)).symm.trans
    (head_eq _ _ (packed_eq R i l) (fun j _ => values_small i hi l hl j)).symm

open IntegerMix

def compare (i : ℕ) :=
  decide (combine (scaled i (extract i)) (singleAt (7+i)) * 10^22 ≤ goal i * IntegerMix.divisor i)

theorem compare_eq (i : ℕ) (hi : i < 7) : checkPart i (goal i) = compare i := by
  have hd : singleAt (7+i) = Packed.decoderNum (7+i) := by
    funext r
    rw [singleAt,indexAt_eq,decoderSingle_eq,decoderShift_eq]
  rw [checkWith_eq _ hi _ (extract_eq i hi),checkWith,compare,hd]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
