module
public import Witsenhausen.IndexedMoments
public import Mathlib.Data.Int.ModEq
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open Packed Ladder

def coeff (i : ℕ) (B : ℤ) :=
  residualCoeff i 0 + residualCoeff i 1 * B + residualCoeff i 2 * B^2 +
  residualCoeff i 3 * B^3 + residualCoeff i 4 * B^4

def values (i : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun k => if k ≤ 244 then raw i k else 0
  | n+1 => IntegerMix.jump i (values i n)

theorem values_zero (i n k : ℕ) (h : 244 < k) : values i n k = 0 := by
  induction n generalizing k with
  | zero => simp [values,not_le.mpr h]
  | succ n ih =>
    rw [values,IntegerMix.jump,ih k h,ih (k+1) (by omega),ih (k+2) (by omega),
      ih (k+3) (by omega),ih (k+4) (by omega)]
    ring

theorem values_eq (i n k : ℕ) (h : k+4*n ≤ 244) : values i n k = entry i n k := by
  rw [IntegerMix.stage_eq i n k h]
  induction n generalizing k with
  | zero => simp [values,IntegerMix.stage,IntegerMix.indexAt_eq,show k ≤ 244 by omega]
  | succ n ih =>
    rw [values,IntegerMix.stage,IntegerMix.indexAt_eq,IntegerMix.jump,IntegerMix.jump,
      ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega),ih (k+3) (by omega),
      ih (k+4) (by omega)]

theorem shift_identity (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    Packed.code B (fun k => f (k+1)) n =
      B*Packed.code B f n + f (n+1) - B^(n+1)*f 0 := by
  induction n with
  | zero => simp [Packed.code]
  | succ n ih =>
    rw [Packed.code,ih,show Packed.code B f (n+1) = f (n+1) + Packed.code B f n * B by rw [Packed.code],pow_succ B (n+1)]
    ring

theorem shift_mod (B : ℤ) (f : ℕ → ℤ) (hf : ∀ k > 244, f k = 0) (j : ℕ) :
    B^j*Packed.code B f 244 ≡ Packed.code B (fun k => f (k+j)) 244 [ZMOD B^245] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' B j,mul_assoc]
    apply (ih.mul_left B).trans
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨-f j,?_⟩
    have h := shift_identity B (fun k => f (k+j)) 244
    rw [hf _ (by omega),zero_add] at h
    simp only [show ∀ k, k+1+j = k+(j+1) by omega] at h
    rw [h]
    ring

theorem next_mod (B : ℤ) (i n : ℕ) :
    coeff i B * Packed.code B (values i n) 244 ≡ Packed.code B (values i (n+1)) 244 [ZMOD B^245] := by
  have h (j) := (shift_mod B (values i n) (values_zero i n) j).mul_left (residualCoeff i j)
  have ht := ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)
  rw [values]
  unfold IntegerMix.jump
  simp only [code_add,code_scale]
  simp only [pow_zero,one_mul,Nat.add_zero,pow_one] at ht
  unfold coeff
  simp only [add_mul,mul_assoc]
  exact ht

def packed (B : ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => Packed.code B (raw i) 244
  | n+1 => (coeff i B * packed B i n) % B^245

theorem packed_eq (B : ℤ) (i n : ℕ) :
    packed B i n ≡ Packed.code B (values i n) 244 [ZMOD B^245] := by
  induction n with
  | zero =>
    have h (m : ℕ) (hm : m ≤ 244) : Packed.code B (raw i) m = Packed.code B (values i 0) m := by
      induction m with
      | zero => simp [Packed.code,values]
      | succ m ih =>
        rw [Packed.code,Packed.code,ih (by omega)]
        simp [values,hm]
    rw [packed,h 244 le_rfl]
  | succ n ih =>
    rw [packed]
    unfold Int.ModEq
    rw [Int.emod_emod]
    exact (ih.mul_left _).trans (next_mod _ _ _)

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
