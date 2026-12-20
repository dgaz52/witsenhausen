module
public import Witsenhausen.SeparateMoments
@[expose] public section

open MeasureTheory Polynomial
namespace Witsenhausen.UpperCertificate.RationalIntegration

/-! Closed decoder moments. Translation to the encoder center leaves a
cubic residual, hence at most seven monomials after squaring. -/

structure Residual where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def translateRow (R : Decoder.Row) (α v w s : ℚ) : Residual :=
  let q := s/(16*10^42)
  ⟨α-q*(R.a+R.b*v+R.c*v^2+R.d*v^3),
    -q*w*(R.b+2*R.c*v+3*R.d*v^2),
    -q*w^2*(R.c+3*R.d*v),
    -q*w^3*R.d⟩

def residual (i : ℕ) (j : ℤ) : Residual :=
  let α := center i/16
  if 0 ≤ j then translateRow (Decoder.row j.toNat) α (16*α-(2*(j:ℚ)+1)) 16 1
  else translateRow (Decoder.row (-j-1).toNat) α ((2*(j:ℚ)+1)-16*α) (-16) (-1)

noncomputable def Residual.eval (R : Residual) (t : ℝ) :=
  (R.a:ℝ)+R.b*t+R.c*t^2+R.d*t^3

def Residual.coeff (R : Residual) : ℕ → ℕ → ℚ
  | 0,0 => 1
  | 1,0 => R.a
  | 1,1 => R.b
  | 1,2 => R.c
  | 1,3 => R.d
  | 2,0 => R.a^2
  | 2,1 => 2*R.a*R.b
  | 2,2 => R.b^2+2*R.a*R.c
  | 2,3 => 2*(R.a*R.d+R.b*R.c)
  | 2,4 => R.c^2+2*R.b*R.d
  | 2,5 => 2*R.c*R.d
  | 2,6 => R.d^2
  | _,_ => 0

theorem Residual.expansion (R : Residual) (t : ℝ) (m r : ℕ) (hr : r ≤ 2) :
    t^m * (R.eval t)^r =
      ∑ k ∈ Finset.range (3*r+1), (R.coeff r k:ℝ)*t^(m+k) := by
  simp_rw [pow_add]
  interval_cases r <;> norm_num [Residual.eval,Residual.coeff,Finset.sum_range_succ] <;> ring

set_option maxHeartbeats 800000 in
theorem residual_eq (i : ℕ) (j : ℤ) (y : ℝ) :
    (shift i:ℝ) - ev y (decoderPoly j) = (residual i j).eval (y-shift i) := by
  unfold residual decoderPoly shift
  dsimp only
  split <;> simp only [uniCubic,map_mul,map_add,map_sub,map_pow,map_ofNat,ev_C,ev_X,
    map_neg,translateRow,Residual.eval] <;> push_cast <;> ring

def powerBand (a b : ℚ) (m : ℕ) := (b^(m+1)-a^(m+1))/(m+1:ℚ)

def closedBin (i : ℕ) (j : ℤ) (r m : ℕ) : ℚ :=
  let α := center i / 16
  ∑ k ∈ Finset.range (3*r+1),
    (residual i j).coeff r k * powerBand (lower j-α) (upper j-α) (m+k)

theorem binMoment_closed (i : ℕ) (j : ℤ) (r m : ℕ) (hr : r ≤ 2) :
    binMoment i j r m = closedBin i j r m := by
  apply Rat.cast_injective (α := ℝ)
  rw [binMoment,interval_eq]
  have h (y : ℝ) :
      ev y ((X - C (shift i))^m * (C (shift i) - decoderPoly j)^r) =
        (y-(shift i:ℝ))^m * ((residual i j).eval (y-shift i))^r := by
    rw [map_mul,map_pow,map_pow,map_sub,map_sub,ev_X,ev_C,residual_eq]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun t => t^m * ((residual i j).eval t)^r) (shift i:ℝ)]
  simp_rw [Residual.expansion _ _ _ _ hr]
  unfold closedBin
  dsimp only
  rw [intervalIntegral.integral_finsetSum, Rat.cast_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul,integral_pow]
    unfold powerBand shift
    push_cast
    rfl
  · exact fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _

def closedDecoder (i r m : ℕ) : ℚ :=
  ∑ j ∈ selectedBins i, closedBin i j r m

theorem decoderMoment_closed (i r m : ℕ) (hr : r ≤ 2) :
    decoderMoment i r m = closedDecoder i r m :=
  Finset.sum_congr rfl fun j _ => binMoment_closed i j r m hr

theorem mix_closed (i : ℕ) :
    mix (encoderMoment i) (decoderMoment i) = mix (encoderMoment i) (closedDecoder i) := by
  unfold mix
  simp_rw [decoderMoment_closed i 0 _ (by decide), decoderMoment_closed i 1 _ (by decide),
    decoderMoment_closed i 2 _ (by decide)]

end Witsenhausen.UpperCertificate.RationalIntegration
