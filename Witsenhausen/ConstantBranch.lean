module
public import Witsenhausen.SourceCache
public import Witsenhausen.IntegerMix
public import Witsenhausen.PackedDecoder
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix

open Ladder

def constantWeight : ℤ := 398942280401433 * raw 6 0

theorem constant_source (l : ℕ) (hl : l ≤ 61) :
    sourceNumerators 6 l = if l = 0 then constantWeight else 0 := by
  dsimp only [sourceNumerators]
  rw [(sweep_spec 6 61).2.2 l hl]
  cases l with
  | zero => simp [entry,layer,base,constantWeight]
  | succ l =>
    have h : 0 < 245-4*(l+1) := by omega
    have r (j : ℕ) : residualCoeff 6 j = 0 := by simp [residualCoeff]
    simp [entry,layer,h,r]

theorem constant_row (D : ℕ → ℕ → ℤ) (n : ℕ) :
    row (sourceNumerators 6) D n = constantWeight * D 2 (2*n) := by
  rw [row,(column_eq _ _ _ _).2,Finset.sum_eq_single 0]
  · simp only [pair,zero_add,Nat.sub_zero]
    rw [constant_source _ (by decide), constant_source _ (by decide),constant_source _ (by decide)]
    simp
  · intro l hl hn
    rw [Finset.mem_range,lt_min_iff] at hl
    rw [pair,constant_source _ (by omega),constant_source _ (by omega),constant_source _ (by omega)]
    simp [hn]
  · simp

def scalar (D : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => D 2 0
  | n+1 => 2*((n:ℤ)+1)*scalar D n + (-1)^(n+1)*D 2 (2*(n+1))

theorem scalar_eq (D : ℕ → ℕ → ℤ) (n : ℕ) :
    partialSum (sourceNumerators 6) D n = constantWeight * scalar D n := by
  induction n with
  | zero => rw [partialSum,constant_row,scalar,Nat.mul_zero]
  | succ n ih =>
    rw [partialSum,constant_row,scalar,ih]
    ring

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
