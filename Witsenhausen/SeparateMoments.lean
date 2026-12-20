module
public import Witsenhausen.RationalUpper
@[expose] public section

open MeasureTheory Polynomial
namespace Witsenhausen.UpperCertificate.RationalIntegration

/-! Separating source moments from observation moments. All the
Gaussian expansion coefficients and source moments are independent
of the decoder bin. The shifts are chosen at the encoder centers. -/

noncomputable section

private structure Split (a b c d : ℚ) (f : ℝ → ℝ → ℝ) (q : ℚ) : Prop where
  inner : ∀ x, Continuous (f x)
  outer : Continuous (fun x => ∫ y in (c:ℝ)..(d:ℝ), f x y)
  val : (∫ x in (a:ℝ)..(b:ℝ), ∫ y in (c:ℝ)..(d:ℝ), f x y) = (q:ℝ)

namespace Split

variable {a b c d : ℚ} {f g : ℝ → ℝ → ℝ} {p q : ℚ}

private theorem prod (P Q : ℚ[X]) :
    Split a b c d (fun x y => ev x P * ev y Q) (interval P a b * interval Q c d) := by
  have hc (R : ℚ[X]) : Continuous (fun x => ev x R) := R.continuous_eval₂ _
  constructor
  · exact fun x => continuous_const.mul (hc Q)
  · simp_rw [intervalIntegral.integral_const_mul]
    exact (hc P).mul continuous_const
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_mul_const, Rat.cast_mul,interval_eq,interval_eq]

private theorem scale (t : ℚ) (hf : Split a b c d f p) :
    Split a b c d (fun x y => (t:ℝ)*f x y) (t*p) := by
  constructor
  · exact fun x => continuous_const.mul (hf.inner x)
  · simp_rw [intervalIntegral.integral_const_mul]
    exact continuous_const.mul hf.outer
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [hf.val,Rat.cast_mul]

private theorem sum {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ) (Q : ι → ℚ)
    (h : ∀ i ∈ s, Split a b c d (F i) (Q i)) :
    Split a b c d (fun x y => ∑ i ∈ s, F i x y) (∑ i ∈ s, Q i) := by
  have hi (x : ℝ) : (∫ y in (c:ℝ)..(d:ℝ), ∑ i ∈ s, F i x y) =
      ∑ i ∈ s, ∫ y in (c:ℝ)..(d:ℝ), F i x y :=
    intervalIntegral.integral_finsetSum (fun i hi => ((h i hi).inner x).intervalIntegrable _ _)
  constructor
  · exact fun x => continuous_finsetSum _ fun i hi => (h i hi).inner x
  · simp_rw [hi]
    exact continuous_finsetSum _ fun i hi => (h i hi).outer
  · simp_rw [hi]
    rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).outer.intervalIntegrable _ _),
      Rat.cast_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).val

private theorem add (hf : Split a b c d f p) (hg : Split a b c d g q) :
    Split a b c d (fun x y => f x y + g x y) (p+q) := by
  have h (x : ℝ) := intervalIntegral.integral_add
    ((hf.inner x).intervalIntegrable (c:ℝ) (d:ℝ) (μ := volume))
    ((hg.inner x).intervalIntegrable _ _)
  constructor
  · exact fun x => (hf.inner x).add (hg.inner x)
  · simp_rw [h]
    exact hf.outer.add hg.outer
  · simp_rw [h]
    rw [intervalIntegral.integral_add (hf.outer.intervalIntegrable _ _)
      (hg.outer.intervalIntegrable _ _),hf.val,hg.val,Rat.cast_add]

end Split

def uniCubic (R : Decoder.Row) (z : ℚ[X]) :=
  (C (R.a:ℚ)+C (R.b:ℚ)*z+C (R.c:ℚ)*z^2+C (R.d:ℚ)*z^3)*C (1/(16*10^42))

def decoderPoly (j : ℤ) : ℚ[X] :=
  if 0 ≤ j then uniCubic (Decoder.row j.toNat) (16*X-C (2*(j:ℚ)+1))
  else -uniCubic (Decoder.row (-j-1).toNat) (C (2*(j:ℚ)+1)-16*X)

theorem decoderPoly_eval (j : ℤ) (x y : ℝ) :
    ev₂ x y (G j) = ev y (decoderPoly j) := by
  unfold decoderPoly G
  split <;> simp [uniCubic,cubic,K,map_ofNat]

def shift (i : ℕ) : ℚ := center i / 16

def encoderMoment (i l : ℕ) :=
  interval (sourcePoly * (C (shift i) - F i)^l) (edge i) (edge (i+1))

def binMoment (i : ℕ) (j : ℤ) (r m : ℕ) :=
  interval ((X - C (shift i))^m * (C (shift i) - decoderPoly j)^r) (lower j) (upper j)

def factor (n l : ℕ) : ℚ :=
  398942280401433/10^15 * ((-1/2)^n / n.factorial) * ((2*n).choose l)

def mix (E : ℕ → ℚ) (D : ℕ → ℕ → ℚ) :=
  ∑ n ∈ Finset.range 201, ∑ l ∈ Finset.range (2*n+1),
    factor n l * ((E (l+2)*D 0 (2*n-l) + (-2)*(E (l+1)*D 1 (2*n-l))) +
      E l*D 2 (2*n-l))

private def term (h u v w : ℝ) (n l : ℕ) : ℝ :=
  (factor n l:ℝ) * ((h*u^(l+2)*(v^(2*n-l)*w^0) + (-2)*(h*u^(l+1)*(v^(2*n-l)*w^1))) +
    h*u^l*(v^(2*n-l)*w^2))

private lemma expand (h u v w : ℝ) :
    h*(normalMajor (u+v)*(w-u)^2) =
      ∑ n ∈ Finset.range 201, ∑ l ∈ Finset.range (2*n+1), term h u v w n l := by
  unfold normalMajor expSum
  simp_rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show (-((u+v)^2/2))^n = (-1/2)^n * (u+v)^(2*n) by
    rw [pow_mul,← mul_pow]; congr 1; ring, add_pow]
  simp_rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold term factor
  push_cast
  ring

private lemma moment_product (i : ℕ) (j : ℤ) (l r m : ℕ) :
    Split (edge i) (edge (i+1)) (lower j) (upper j)
      (fun x y => ev x sourcePoly*((shift i:ℝ)-ev x (F i))^l *
        ((y-(shift i:ℝ))^m * ((shift i:ℝ)-ev y (decoderPoly j))^r))
      (encoderMoment i l * binMoment i j r m) := by
  unfold encoderMoment binMoment
  have he (y : ℝ) : ev y ((X - C (shift i))^m * (C (shift i) - decoderPoly j)^r) =
      (y-(shift i:ℝ))^m * ((shift i:ℝ)-ev y (decoderPoly j))^r := by
    rw [map_mul,map_pow,map_pow,map_sub,map_sub,ev_X,ev_C]
  have hx (x : ℝ) : ev x (sourcePoly * (C (shift i) - F i)^l) =
      ev x sourcePoly*((shift i:ℝ)-ev x (F i))^l := by
    rw [map_mul,map_pow,map_sub,ev_C]
  simp_rw [← he,← hx]
  exact Split.prod _ _

set_option maxHeartbeats 800000 in
theorem rectangle_mix (i : ℕ) (j : ℤ) :
    rectangle (secondPoly (F i) (G j)) (edge i) (edge (i+1)) (lower j) (upper j) =
      mix (encoderMoment i) (binMoment i j) := by
  apply Rat.cast_injective (α := ℝ)
  rw [rectangle_eq]
  have he (x y : ℝ) : ev₂ x y (secondPoly (F i) (G j)) =
      ∑ n ∈ Finset.range 201, ∑ l ∈ Finset.range (2*n+1),
        term (ev x sourcePoly) ((shift i:ℝ)-ev x (F i)) (y-(shift i:ℝ))
          ((shift i:ℝ)-ev y (decoderPoly j)) n l := by
    rw [secondPoly_eval,decoderPoly_eval,← expand]
    congr 3 <;> ring
  simp_rw [he]
  unfold mix
  refine Split.val ?_
  refine Split.sum _ (fun n x y => ∑ l ∈ Finset.range (2*n+1),
    term (ev x sourcePoly) ((shift i:ℝ)-ev x (F i)) (y-(shift i:ℝ))
      ((shift i:ℝ)-ev y (decoderPoly j)) n l) _ ?_
  intro n _
  refine Split.sum _ (fun l x y =>
    term (ev x sourcePoly) ((shift i:ℝ)-ev x (F i)) (y-(shift i:ℝ))
      ((shift i:ℝ)-ev y (decoderPoly j)) n l) _ ?_
  intro l _
  have h := Split.scale (factor n l)
    (((moment_product i j (l+2) 0 (2*n-l)).add
      (Split.scale (-2) (moment_product i j (l+1) 1 (2*n-l)))).add
        (moment_product i j l 2 (2*n-l)))
  simpa only [term,Rat.cast_neg,Rat.cast_ofNat] using h

theorem mix_sum {ι : Type} (s : Finset ι) (E : ℕ → ℚ) (D : ι → ℕ → ℕ → ℚ) :
    (∑ j ∈ s, mix E (D j)) = mix E (fun r m => ∑ j ∈ s, D j r m) := by
  unfold mix
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]

def selectedBins (i : ℕ) := binIndex.filter fun j : ℤ => |2*(j:ℚ)+1-center i| ≤ 160

def decoderMoment (i r m : ℕ) := ∑ j ∈ selectedBins i, binMoment i j r m

def separatedTotal := firstTotal +
  (∑ i ∈ Finset.range 14, mix (encoderMoment i) (decoderMoment i)) + 4/10^12

theorem total_separated : total = separatedTotal := by
  unfold total separatedTotal secondTotal
  rw [Finset.sum_comm]
  apply congrArg (fun t : ℚ => firstTotal + t + 4/10^12)
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold decoderMoment
  rw [← mix_sum (selectedBins i) (encoderMoment i) (binMoment i)]
  unfold selectedBins
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by rw [secondCell,rectangle_mix]

theorem separated_upper : controlMinCost (1/25) 5 ≤ (separatedTotal:ℝ) :=
  total_separated ▸ rational_upper

end
end Witsenhausen.UpperCertificate.RationalIntegration
