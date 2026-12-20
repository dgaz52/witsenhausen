module

public import Witsenhausen.ChainRounding

@[expose] public section

/-!
# Averaging the two-gap correction

The two rounded gaps use a common shift. A weighted square inequality
controls the variance of every linear combination without independence.
Cubic Taylor bounds verify the decimal divisor in the triple tables.
-/

open MeasureTheory Filter Real Set
namespace Witsenhausen.ChainCertificate
noncomputable section

def tripleDivisor (B : ℝ) := 1 + 0.000157 + 0.000027*B^2

private theorem exp_remainder {x : ℝ} (hx : |x| ≤ 21/80) :
    exp x ≤ 1+x+0.6*x^2 := by
  have hh := (abs_le.mp (Real.exp_bound (by linarith : |x| ≤ 1) (by decide : 0 < 3))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have he : |x|^3 ≤ 21/80*x^2 := by
    rw [show |x|^3 = |x| * x^2 by rw [pow_succ,sq_abs,mul_comm]]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  linarith [sq_nonneg x]

private theorem exp_shift {x : ℝ} (hx : |x| ≤ 21/80) :
    exp (x+(1/80)^2) ≤ 1.000157 * (1+x+0.6*x^2) := by
  have h : exp ((1/80)^2) ≤ 1.000157 := by
    apply (exp_remainder (by norm_num : |((1:ℝ)/80)^2| ≤ 21/80)).trans
    norm_num
  rw [add_comm,exp_add]
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (exp_remainder hx) (by norm_num))

private theorem linear_square (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (|a|+|b|) * (|a| * x^2+|b| * y^2) := by
  have e : 2*(a*x)*(b*y) ≤ |a| * |b| * (x^2+y^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hp : 2*|x| * |y| ≤ x^2+y^2 := by nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
    linarith [mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
  nlinarith [congrArg (fun t => t*x^2) (sq_abs a), congrArg (fun t => t*y^2) (sq_abs b)]

/-- An outcome may be inactive, for example if a gap is out of range or
a vertex overflows. Only active outcomes need a log upper estimate. -/
theorem triple_average {t g a b B c : ℝ} {X Y F : ℝ → ℝ}
    (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y)
    (hc : 0 ≤ c) (hab : |a| + |b| ≤ B) (hB : B ≤ 21)
    (hi : Integrable F phase)
    (hF : ∀ z ∈ Ico (0:ℝ) 1, 0 < F z →
      F z * tripleDivisor B ≤ c * exp (a*(X z-t)+b*(Y z-g)+(1/80)^2)) :
    (∫ z, F z ∂phase) ≤ c := by
  let U := fun z => X z-t
  let V := fun z => Y z-g
  let L := fun z => a*U z+b*V z
  let Q := fun z => |a| * (U z)^2 + |b| * (V z)^2
  let P := fun z => (1+L z) + (0.6*B)*Q z
  have hu : Integrable U phase := hX.integrable.sub (integrable_const _)
  have hv : Integrable V phase := hY.integrable.sub (integrable_const _)
  have hu2 : Integrable (fun z => (U z)^2) phase := hX.integrable_comp (by norm_num) (fun x => (x-t)^2)
  have hv2 : Integrable (fun z => (V z)^2) phase := hY.integrable_comp (by norm_num) (fun x => (x-g)^2)
  have hl : Integrable L phase := (hu.const_mul a).add (hv.const_mul b)
  have hq : Integrable Q phase := (hu2.const_mul _).add (hv2.const_mul _)
  have hp : Integrable P phase := ((integrable_const _).add hl).add (hq.const_mul _)
  have h0 : 0 ≤ B := le_trans (by positivity) hab
  have he : (∫ z, L z ∂phase) = 0 := by
    unfold L
    rw [integral_add (hu.const_mul a) (hv.const_mul b),integral_const_mul,integral_const_mul]
    unfold U V
    rw [integral_sub hX.integrable (integrable_const _), integral_sub hY.integrable (integrable_const _),
      hX.mean,hY.mean]
    simp
  have hq' : (∫ z, Q z ∂phase) ≤ B*((1/80)^2/4) := by
    unfold Q
    rw [integral_add (hu2.const_mul _) (hv2.const_mul _),integral_const_mul,integral_const_mul]
    unfold U V
    linarith [mul_le_mul_of_nonneg_left (hX.variance (by norm_num)) (abs_nonneg a),
      mul_le_mul_of_nonneg_left (hY.variance (by norm_num)) (abs_nonneg b)]
  have hp' : 1.000157 * (∫ z, P z ∂phase) ≤ tripleDivisor B := by
    have hi1 : Integrable (fun z => 1+L z) phase := (integrable_const _).add hl
    unfold P tripleDivisor
    rw [integral_add hi1 (hq.const_mul _),integral_add (integrable_const _) hl,
      integral_const_mul,he,integral_const,probReal_univ,one_smul]
    linarith [mul_le_mul_of_nonneg_left hq' h0,sq_nonneg B]
  have hm : (∫ z, F z * tripleDivisor B ∂phase) ≤ ∫ z, c*(1.000157 * P z) ∂phase := by
    apply integral_mono_ae (hi.mul_const _) ((hp.const_mul _).const_mul _)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with z hz
    have hx : |U z| ≤ 1/80 := (hX.error z hz).le
    have hy : |V z| ≤ 1/80 := (hY.error z hz).le
    have hL : |L z| ≤ 21/80 := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg a),
        mul_le_mul_of_nonneg_left hy (abs_nonneg b)]
    have hQ : (L z)^2 ≤ B*Q z :=
      (linear_square a b (U z) (V z)).trans (mul_le_mul_of_nonneg_right hab
        (show 0 ≤ Q z by unfold Q; positivity))
    have hE : exp (L z+(1/80)^2) ≤ 1.000157 * P z := by
      unfold P
      linarith [exp_shift hL]
    apply le_trans _ (mul_le_mul_of_nonneg_left hE hc)
    by_cases hpos : 0 < F z
    · exact hF z hz hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos)
        (show 0 ≤ tripleDivisor B by unfold tripleDivisor; positivity)).trans
        (mul_nonneg hc (exp_pos _).le)
  rw [integral_mul_const,integral_const_mul,integral_const_mul] at hm
  exact le_of_mul_le_mul_right (hm.trans (mul_le_mul_of_nonneg_left hp' hc))
    (show 0 < tripleDivisor B by unfold tripleDivisor; positivity)

end
end Witsenhausen.ChainCertificate
