module
public import Witsenhausen.ResidueBound
public import Mathlib.Analysis.Convex.Deriv
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace ChainCertificate

/-! A quadratic interpolation estimate on the short residue cells.
For translated chains the individual conditional costs stay fixed. -/

noncomputable def profile (m : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range 19, weight x i * m i

private noncomputable def slope (x : ℝ) (i : ℕ) :=
  weight x i * (-source x i / 25)

private noncomputable def curvature (x : ℝ) (i : ℕ) :=
  weight x i * ((source x i)^2/625 - 1/25)

private lemma weight_deriv (x : ℝ) (i : ℕ) :
    HasDerivAt (fun v => weight v i) (slope x i) x := by
  have hu : HasDerivAt (fun v => source v i) 1 x :=
    (hasDerivAt_id' x).add_const _
  convert (((hu.pow 2).neg).div_const 50).exp using 1
  · rfl
  simp only [Pi.neg_apply, Pi.pow_apply]
  unfold slope weight
  ring

private lemma slope_deriv (x : ℝ) (i : ℕ) :
    HasDerivAt (fun v => slope v i) (curvature x i) x := by
  have hu : HasDerivAt (fun v => source v i) 1 x :=
    (hasDerivAt_id' x).add_const _
  convert (weight_deriv x i).mul (hu.neg.div_const 25) using 1
  · rfl
  simp only [Pi.neg_apply]
  unfold curvature slope
  ring

private lemma curvature_le (x : ℝ) (i : ℕ) :
    curvature x i ≤ 0.36 * weight x i + 0.0002 := by
  have h6 : (400:ℝ) ≤ exp 6 := by
    rw [show (6:ℝ) = (6:ℕ)*1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6)
  have hneg : exp (-6) ≤ (1:ℝ)/400 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h6
  let z := (source x i)^2/50
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (z-6)) (exp_pos (-z)).le
  rw [← exp_add, show -z+(z-6) = -6 by ring] at h
  unfold curvature weight
  rw [neg_div]
  unfold z at h
  nlinarith only [h, hneg]

private lemma profile_deriv (m : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (profile m) (∑ i ∈ Finset.range 19, slope x i * m i) x :=
  HasDerivAt.fun_sum (A := fun i v => weight v i * m i)
    (fun i _ => (weight_deriv x i).mul_const (m i))

private lemma profile_deriv2 (m : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (profile m)) (∑ i ∈ Finset.range 19, curvature x i * m i) x := by
  rw [show deriv (profile m) = fun v => ∑ i ∈ Finset.range 19, slope v i * m i from
    funext fun v => (profile_deriv m v).deriv]
  exact HasDerivAt.fun_sum (A := fun i v => slope v i * m i)
    (fun i _ => (slope_deriv x i).mul_const (m i))

theorem profile_curvature (m : ℕ → ℝ) (hn : ∀ i ∈ Finset.range 19, 0 ≤ m i) (x : ℝ) :
    deriv (deriv (profile m)) x ≤ 0.36 * profile m x +
      0.0002 * (∑ i ∈ Finset.range 19, m i) := by
  rw [(profile_deriv2 m x).deriv, profile, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  apply (mul_le_mul_of_nonneg_right (curvature_le x i) (hn i hi)).trans_eq
  ring

private lemma ratio_le {x v : ℝ} (hx : |x| ≤ 203/160) (hv : |v| ≤ 203/160)
    (hd : |x-v| ≤ 203/6400) (i : ℕ) (hi : i ∈ Finset.range 19) :
    weight v i ≤ 1.04 * weight x i := by
  have hi' : (i:ℝ) ≤ 18 := by exact_mod_cast (show i ≤ 18 by
    have := Finset.mem_range.mp hi
    omega)
  have hsum : |source x i + source v i| ≤ 50 := by
    unfold source
    obtain ⟨hx1,hx2⟩ := abs_le.mp hx
    obtain ⟨hv1,hv2⟩ := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (α := ℝ) i)], by linarith⟩
  have hd' : |source x i-source v i| ≤ 203/6400 := by
    simpa [source] using hd
  have he : (source x i)^2 - (source v i)^2 ≤ (203/6400)*50 := by
    rw [sq_sub_sq]
    apply (le_abs_self _).trans
    rw [abs_mul, mul_comm]
    exact mul_le_mul hd' hsum (abs_nonneg _) (by norm_num)
  have hz := add_one_le_exp ((source v i)^2/50 - (source x i)^2/50)
  have h := mul_le_mul_of_nonneg_left hz (exp_pos (-(source v i)^2/50)).le
  rw [← exp_add, show -(source v i)^2/50 + ((source v i)^2/50 - (source x i)^2/50) =
    -(source x i)^2/50 by ring] at h
  have hh : 0.968 ≤ (source v i)^2/50 - (source x i)^2/50 + 1 := by linarith
  unfold weight
  linarith only [(mul_le_mul_of_nonneg_left hh (exp_pos (-(source v i)^2/50)).le).trans h,
    exp_pos (-(source v i)^2/50)]

private lemma center_le {m : ℕ → ℝ} (hn : ∀ i ∈ Finset.range 19, 0 ≤ m i)
    {x : ℝ} (hx : |x| ≤ 203/160) (h : profile m x < 0.772) : m 9 ≤ 1 := by
  have hw : 0.9 ≤ weight x 9 := by
    unfold weight source
    norm_num
    apply le_trans _ (add_one_le_exp _)
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    nlinarith
  have ht : weight x 9 * m 9 ≤ profile m x :=
    Finset.single_le_sum (f := fun i => weight x i * m i)
      (fun i hi => mul_nonneg (exp_pos _).le (hn i hi)) (by simp)
  linarith only [h,ht,mul_le_mul_of_nonneg_right hw (hn 9 (by simp))]

private lemma corrected_concave {a b : ℝ} {m : ℕ → ℝ}
    (h : ∀ v ∈ Icc a b, deriv (deriv (profile m)) v ≤ 0.36) :
    ConcaveOn ℝ (Icc a b) (fun v => profile m v - 0.36*v^2/2) := by
  let F := fun v => profile m v - 0.36*v^2/2
  have h1 (v : ℝ) : HasDerivAt F (deriv (profile m) v - 0.36*v) v := by
    have hp := (profile_deriv m v).differentiableAt.hasDerivAt
    convert hp.sub ((((hasDerivAt_id' v).pow 2).const_mul 0.36).div_const 2) using 1
    ring
  have h2 (v : ℝ) : HasDerivAt (deriv F) (deriv (deriv (profile m)) v - 0.36) v := by
    rw [show deriv F = fun u => deriv (profile m) u - 0.36*u from funext fun u => (h1 u).deriv]
    simpa using! (profile_deriv2 m v).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' v).const_mul 0.36)
  exact concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    (fun v _ => (h1 v).differentiableAt.differentiableWithinAt)
    (fun v _ => (h2 v).differentiableAt.differentiableWithinAt)
    (fun v hv => (h2 v).deriv.trans_le (sub_nonpos.mpr (h v hv)))

noncomputable def trial (B H : ℝ) (c : ℕ → ℝ) (x ε : ℝ) (i : ℕ) :=
  m_c (1/25) B H c (source x i) + ε

set_option maxHeartbeats 600000 in
/-- Testing the central state at every vertex cancels the terms linear
in displacement when summed on the symmetric chain. -/
theorem trial_sum_le {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    (x ε : ℝ) : trial B H c x ε 9 ≤ 1 →
    (∑ i ∈ Finset.range 19, trial B H c x ε i) ≤ 260 := by
  intro ht
  have hk : (0:ℝ) < 1/25 := by norm_num
  let t := f_min (1/25) B H c (source x 9)
  have h (i : ℕ) : trial B H c x ε i ≤ Q_c (1/25) B H c (source x i) t + ε := by
    unfold trial
    rw [← Q_c_f_min_eq_m_c hk hB H hc]
    exact add_le_add (f_min_isMinOn hk hB H hc _ (mem_univ t)) le_rfl
  refine (Finset.sum_le_sum (s := Finset.range 19) fun i _ => h i).trans ?_
  unfold trial at ht
  rw [← Q_c_f_min_eq_m_c hk hB H hc] at ht
  change Q_c (1/25) B H c (source x 9) t + ε ≤ 1 at ht
  have eq : (∑ i ∈ Finset.range 19, (Q_c (1/25) B H c (source x i) t + ε)) =
      19*(Q_c (1/25) B H c (source x 9) t + ε) + (570:ℝ)/25*(203/80)^2 := by
    unfold Q_c condLoss source
    norm_num [Finset.sum_range_succ]
    ring
  rw [eq]
  linarith only [ht]
private lemma trial_transfer (m : ℝ → ℝ) (hm : Integrable m stdGauss) :
    let G := fun x => exp (-x^2/50) * m (5⁻¹*x)
    Integrable G ∧ (∫ x, G x) = 5 * √(2*π) * (∫ u, m u ∂stdGauss) := by
  intro G
  let F := fun u => m u * gaussianPDFReal 0 1 u
  have hi : Integrable F := by
    rw [stdGauss_eq_withDensity, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hm
    simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using hm
  have he : (∫ u, m u ∂stdGauss) = ∫ u, F u := by
    rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
    simp only [F, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _),
      smul_eq_mul, mul_comm]
  have h : G = fun x => √(2*π) * F (5⁻¹*x) := by
    funext x
    simp only [G,F,gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      show -(5⁻¹*x)^2/2 = -x^2/50 by ring]
    field_simp
  rw [h, he, integral_const_mul, Measure.integral_comp_mul_left F 5⁻¹]
  refine ⟨((integrable_comp_mul_left_iff F (by norm_num : (5:ℝ)⁻¹ ≠ 0)).mpr hi).const_mul _, ?_⟩
  norm_num [smul_eq_mul]
  ring


/-- The continuous optimum controls the profile integral, with any
nonnegative additive allowance per unit mass. -/
theorem trial_integral {ε : ℝ} (he : 0 ≤ ε) :
    ∃ c ∈ CodeCube, Integrable (fun x => profile (trial 12 62 c x ε) x) ∧
      (∫ x in window, profile (trial 12 62 c x ε) x) / (5*√(2*π)) - ε ≤
        controlMinCost (1/25) 5 := by
  have hk : 0 < (1:ℝ)/25 := by norm_num
  have hB : (0:ℝ) ≤ 12 := by norm_num
  obtain ⟨c,hc,hmin⟩ := exists_minimizing_code hk hB 5 62
  rw [controlMinCost_eq_JStar, ← M_val_min_eq_JStar hk (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (2:ℝ) + 2*5 ≤ 12) (by norm_num : (2:ℝ)+2*5+2*5^2 ≤ 62) hc hmin]
  let m := m_c (1/25) 12 62 c
  let G := fun x => exp (-x^2/50) * (m x + ε)
  have hm := integrable_m_c_stdGauss hk hB 5 62 hc
  have hi : Integrable (fun u => m (5*u)+ε) stdGauss :=
    hm.add (integrable_const ε)
  obtain ⟨hg,heq⟩ := trial_transfer _ hi
  have eq : (fun x => exp (-x^2/50) * (m (5*((5:ℝ)⁻¹*x)) + ε)) = G := by
    funext x
    rw [show 5*((5:ℝ)⁻¹*x) = x by ring]
  rw [eq] at hg
  rw [eq, integral_add hm (integrable_const ε), integral_const, probReal_univ, one_smul] at heq
  have ht : Integrable (fun x => ∑ i ∈ Finset.range 19, G (source x i)) :=
    integrable_finsetSum _ fun _ _ => hg.comp_add_right _
  refine ⟨c,hc,ht,?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), mul_comm (M_val _ _ _ _ _ + _)]
  exact (sum_over_window hg fun x => mul_nonneg (exp_pos _).le
    (add_nonneg (m_c_nonneg hk.le _ _ _ _) he)).trans_eq heq

/-- Lower interpolation on each residue cell from two endpoint estimates
valid for the same translated cost vector. -/
theorem profile_interpolate {m : ℕ → ℝ} {a b l r : ℝ}
    (ha : -(203/160:ℝ) ≤ a) (hb : b ≤ 203/160) (hab : a < b) (hq : b-a ≤ 203/6400)
    (hl : l ≤ 0.772) (hr : r ≤ 0.772) (hle : l ≤ profile m a) (hre : r ≤ profile m b)
    (hn : ∀ i ∈ Finset.range 19, 0 ≤ m i)
    (hm : m 9 ≤ 1 → (∑ i ∈ Finset.range 19, m i) ≤ 260) :
    ∀ x ∈ Icc a b, ((b-x)*l+(x-a)*r)/(b-a) - (0.36:ℝ)*(x-a)*(b-x)/2 ≤ profile m x := by
  rintro x ⟨hax,hxb⟩
  have hp : 0 < b-a := by linarith
  have hax' : 0 ≤ x-a := by linarith
  have hxb' : 0 ≤ b-x := by linarith
  by_cases hu : profile m x < 0.772
  · have hx : |x| ≤ 203/160 := abs_le.mpr ⟨ha.trans hax,hxb.trans hb⟩
    have hsum := hm (center_le hn hx hu)
    have hc : ∀ v ∈ Icc a b, deriv (deriv (profile m)) v ≤ 0.36 := by
      rintro v ⟨hav,hvb⟩
      have hv : |v| ≤ 203/160 := abs_le.mpr ⟨ha.trans hav,hvb.trans hb⟩
      have hd : |x-v| ≤ 203/6400 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hrv : profile m v ≤ 1.04*profile m x := by
        unfold profile
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ratio_le hx hv hd i hi) (hn i hi)
      linarith only [profile_curvature m hn v, hrv, hsum, hu]
    have he : (b-x)/(b-a) + (x-a)/(b-a) = 1 := by field_simp; ring
    have h1 := div_nonneg hxb' hp.le
    have h2 := div_nonneg hax' hp.le
    have h := (corrected_concave hc).2 (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le) h1 h2 he
    simp only [smul_eq_mul] at h
    rw [show (b-x)/(b-a)*a + (x-a)/(b-a)*b = x by field_simp; ring] at h
    have eh := add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hle (0.36*a^2/2)) h1)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hre (0.36*b^2/2)) h2)
    have e : ((b-x)*l+(x-a)*r)/(b-a) - (0.36:ℝ)*(x-a)*(b-x)/2 =
        (b-x)/(b-a)*(l-0.36*a^2/2) + (x-a)/(b-a)*(r-0.36*b^2/2) + 0.36*x^2/2 := by
      field_simp
      ring
    rw [e]
    linarith only [eh,h]
  · have hv : ((b-x)*l+(x-a)*r)/(b-a) ≤ 0.772 := by
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hl hxb',mul_le_mul_of_nonneg_left hr hax']
    linarith only [hv,hu,mul_nonneg hax' hxb']

end ChainCertificate
end Witsenhausen

