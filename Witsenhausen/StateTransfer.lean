module
public import Witsenhausen.NamedDecoder
@[expose] public section

open MeasureTheory Real
namespace Witsenhausen.Numeric.Named

private theorem tilt {k l x y a b r t : ℝ} (hle : k ≤ l)
    (ha : k*(a-x)^2 + r ≤ k*(b-x)^2 + t)
    (hb : l*(b-y)^2 + t ≤ l*(a-y)^2 + r)
    (hd : (l-k)*|a-y| < k*(x-y)) : b ≤ a := by
  by_contra! h
  have hp : 0 < (l-k)*(a-y)+k*(x-y) := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (a-y)) (sub_nonneg.mpr hle)]
  linarith only [ha,hb,mul_pos hp (sub_pos.mpr h),
    mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (b-a))]

theorem tilt_sandwich {k l x y B H C h d : ℝ} {c : ℕ → ℝ}
    (hk : 0 < k) (hle : k ≤ l) (hc : c ∈ CodeCube) (hB : 0 ≤ B)
    (hC : ∀ z, |f_min k B H c z| ≤ 2*|z|+C)
    (hd : |x-y| ≤ d) (hh : 0 < h)
    (hb : (l-k)*(2*(|x|+h)+C+|y|) < k*(h-d)) :
    f_min k B H c (x-h) ≤ f_min l B H c y ∧
    f_min l B H c y ≤ f_min k B H c (x+h) := by
  let a := f_min k B H c
  let b := f_min l B H c y
  have ha (z : ℝ) := f_min_isMinOn hk hB H hc z (Set.mem_univ b)
  have hy (z : ℝ) := f_min_isMinOn (hk.trans_le hle) hB H hc y (Set.mem_univ (a z))
  unfold Q_c condLoss at ha hy
  constructor
  · have h1 : |-a (x-h) - -y| ≤ 2*(|x|+h)+C+|y| := by
      have h2 := abs_sub (a (x-h)) y
      rw [show -a (x-h) - -y = -(a (x-h)-y) by ring,abs_neg]
      have e := abs_sub x h
      rw [abs_of_pos hh] at e
      linarith [show |a (x-h)| ≤ _ from hC (x-h)]
    have ha' := ha (x-h)
    have hy' := hy (x-h)
    have h3 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hle)) hb
    have ht := tilt (a := -a (x-h)) (b := -b) (x := -(x-h)) (y := -y)
      (r := R_c B H c (a (x-h))) (t := R_c B H c b) hle
      (by change k*(a (x-h)-(x-h))^2 + _ ≤ _ at ha'; linarith only [ha'])
      (by change l*(b-y)^2 + R_c B H c b ≤ _ at hy'; linarith only [hy'])
      (h3.trans_le (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hd).2]) hk.le))
    exact neg_le_neg_iff.mp ht
  · refine tilt hle (ha (x+h)) (hy (x+h)) ?_
    have h1 : |a (x+h)-y| ≤ 2*(|x|+h)+C+|y| := by
      have e := abs_add_le x h
      rw [abs_of_pos hh] at e
      linarith [abs_sub (a (x+h)) y,show |a (x+h)| ≤ _ from hC (x+h)]
    exact ((mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hle)).trans_lt hb).trans_le
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hd).1]) hk.le)

end Witsenhausen.Numeric.Named
