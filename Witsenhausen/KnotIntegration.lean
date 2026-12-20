module
public import Witsenhausen.ResidueBound
@[expose] public section

/-!
# Integration of the 41 residue values at the Gaussian benchmark

These integers are data. The arithmetic and interpolation consequences
below are separate from verifying the dynamic program that produced them.
Reflection places the samples at 81 equally spaced knots.
-/

open MeasureTheory Real Set
namespace Witsenhausen.ChainCertificate

def sampleValues : List ℕ :=
  [771673203085, 771666902392, 771662246804, 771659200416,
   771654417102, 771651379767, 771645503498, 771640184017,
   771636987756, 771635744704, 771632524823, 771627659100,
   771621547206, 771617578591, 771615768787, 771615595595,
   771612576805, 771605995562, 771601588275, 771599360424,
   771599316992, 771599583713, 771594453074, 771589438359,
   771586621252, 771586006071, 771587596633, 771586384939,
   771581057827, 771577941503, 771577038794, 771578352117,
   771579989092, 771576412418, 771573301771, 771571914137,
   771572749372, 771575807936, 771574614536, 771571689709,
   771570559867]

def nodeValue (j : ℕ) : ℕ :=
  min 772000000000 (sampleValues[(40-j)+(j-40)]?.getD 0)

noncomputable def knot (j : ℕ) : ℝ := ((j:ℝ) - 40) * (203/6400)
noncomputable def ordinate (j : ℕ) : ℝ := (nodeValue j:ℝ) / 10^12

theorem ordinate_le (j : ℕ) : ordinate j ≤ 0.772 := by
  have h : (nodeValue j:ℝ) ≤ 772000000000 := by
    exact_mod_cast (show nodeValue j ≤ 772000000000 from min_le_left _ _)
  unfold ordinate
  linarith

def doubledSum : ℕ → ℕ
  | 0 => 0
  | n+1 => doubledSum n + (nodeValue n + nodeValue (n+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem doubledSum_check : doubledSum 80 = 2 * 61728529826690 := by decide +kernel

theorem ordinate_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (ordinate j + ordinate (j+1))) = (doubledSum n:ℝ)/10^12 := by
  induction n with
  | zero => simp [doubledSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,doubledSum]
    unfold ordinate
    push_cast
    ring

noncomputable def barrier (a b l r x : ℝ) : ℝ :=
  ((b-x)*l+(x-a)*r)/(b-a) - (0.36:ℝ)*(x-a)*(b-x)/2

theorem barrier_area {a b : ℝ} (hab : a < b) (l r : ℝ) :
    (∫ x in a..b, barrier a b l r x) =
      (b-a)/2*(l+r) - 0.36*(b-a)^3/12 := by
  let F := fun x : ℝ => ((b*x-x^2/2)*l+(x^2/2-a*x)*r)/(b-a) -
    0.36*((a+b)*x^2/2 - x^3/3 - a*b*x)/2
  have hd (x : ℝ) : HasDerivAt F (barrier a b l r x) x := by
    unfold F barrier
    have h1 := (hasDerivAt_id' x).const_mul b
    have h2 := ((hasDerivAt_id' x).pow 2).div_const 2
    have h3 := ((hasDerivAt_id' x).pow 3).div_const 3
    have h4 := (((h1.sub h2).mul_const l).add
      ((h2.sub ((hasDerivAt_id' x).const_mul a)).mul_const r)).div_const (b-a)
    have h5 := ((((h2.const_mul (a+b)).sub h3).sub
      ((hasDerivAt_id' x).const_mul (a*b))).const_mul 0.36).div_const 2
    convert h4.sub h5 using 1
    · funext t
      simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
      ring
    · ring
  have hi : Continuous (barrier a b l r) := by unfold barrier; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.intervalIntegrable a b)]
  unfold F
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem knot_integral {F : ℝ → ℝ} (hi : Integrable F)
    (h : ∀ j < 80, ∀ x ∈ Icc (knot j) (knot (j+1)),
      barrier (knot j) (knot (j+1)) (ordinate j) (ordinate (j+1)) x ≤ F x) :
    let q := (203:ℝ)/6400
    q * 61728529826690 / 10^12 - 0.36 * (203/80) * q^2/12 ≤ ∫ x in window, F x := by
  intro q
  have hs (j : ℕ) : knot (j+1) - knot j = q := by unfold knot q; push_cast; ring
  have hi' (j : ℕ) (_hj : j < 80) : IntervalIntegrable F volume (knot j) (knot (j+1)) :=
    hi.intervalIntegrable
  have hsum : (∑ j ∈ Finset.range 80, (q/2*(ordinate j+ordinate (j+1)) - 0.36*q^3/12)) ≤
      ∫ x in knot 0..knot 80, F x := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals hi']
    refine Finset.sum_le_sum fun j hj => ?_
    have hlt : knot j < knot (j+1) := sub_pos.mp ((hs j).symm ▸ (by unfold q; norm_num : 0 < q))
    have he := barrier_area hlt (ordinate j) (ordinate (j+1))
    rw [hs] at he
    rw [← he]
    apply intervalIntegral.integral_mono_on hlt.le _ hi.intervalIntegrable (h j (Finset.mem_range.mp hj))
    exact Continuous.intervalIntegrable (by unfold barrier; fun_prop) _ _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,ordinate_sum,doubledSum_check,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold window
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num :
    -(203/160:ℝ) ≤ 203/160)]
  rw [show knot 0 = -(203/160:ℝ) by norm_num [knot],
      show knot 80 = (203/160:ℝ) by norm_num [knot]] at hsum
  refine le_trans (le_of_eq ?_) hsum
  unfold q
  norm_num

theorem normalized_margin :
    let q := (203:ℝ)/6400
    0.1561947 < (q*61728529826690/10^12 - 0.36*(203/80)*q^2/12) / (5*√(2*π))
      - (1/100+1/8)*(1/80)^2 := by
  have hpi : √(2*π) ≤ 2.5066283 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  intro q
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpi (by norm_num : (0:ℝ) ≤ 5)) (by positivity))
  norm_num [q]

end Witsenhausen.ChainCertificate
