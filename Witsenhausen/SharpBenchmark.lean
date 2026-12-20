module
public import Witsenhausen.BenchmarkUpper
public import Witsenhausen.ClosedKnot00
public import Witsenhausen.ClosedKnot01
public import Witsenhausen.ClosedKnot02
public import Witsenhausen.ClosedKnot03
public import Witsenhausen.ClosedKnot04
public import Witsenhausen.ClosedKnot05
public import Witsenhausen.ClosedKnot06
public import Witsenhausen.ClosedKnot07
public import Witsenhausen.ClosedKnot08
public import Witsenhausen.ClosedKnot09
public import Witsenhausen.ClosedKnot10
public import Witsenhausen.ClosedKnot11
public import Witsenhausen.ClosedKnot12
public import Witsenhausen.ClosedKnot13
public import Witsenhausen.ClosedKnot14
public import Witsenhausen.ClosedKnot15
public import Witsenhausen.ClosedKnot16
public import Witsenhausen.ClosedKnot17
public import Witsenhausen.ClosedKnot18
public import Witsenhausen.ClosedKnot19
public import Witsenhausen.ClosedKnot20
public import Witsenhausen.ClosedKnot21
public import Witsenhausen.ClosedKnot22
public import Witsenhausen.ClosedKnot23
public import Witsenhausen.ClosedKnot24
public import Witsenhausen.ClosedKnot25
public import Witsenhausen.ClosedKnot26
public import Witsenhausen.ClosedKnot27
public import Witsenhausen.ClosedKnot28
public import Witsenhausen.ClosedKnot29
public import Witsenhausen.ClosedKnot30
public import Witsenhausen.ClosedKnot31
public import Witsenhausen.ClosedKnot32
public import Witsenhausen.ClosedKnot33
public import Witsenhausen.ClosedKnot34
public import Witsenhausen.ClosedKnot35
public import Witsenhausen.ClosedKnot36
public import Witsenhausen.ClosedKnot37
public import Witsenhausen.ClosedKnot38
public import Witsenhausen.ClosedKnot39
public import Witsenhausen.ClosedKnot40
@[expose] public section



/-!
A tighter interpolation allowance using the same 41 certificates.
Bound the unweighted trial sum by 166 using symmetry around the center.
The tangent estimate at 5.3 then bounds the profile curvature by
0.304 * 1.04 * 0.772 + 0.0004 * 166 < 0.3105.
-/

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen.ChainCertificate.Refined
set_option maxHeartbeats 4000000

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
    curvature x i ≤ 0.304 * weight x i + 0.0004 := by
  have he : (200:ℝ) ≤ exp 5.3 := by
    by_contra! h
    have h₁ : exp 5.3 ^ 10 < (200:ℝ)^10 :=
      pow_lt_pow_left₀ h (exp_pos _).le (by decide)
    have h₂ : (200:ℝ)^10 ≤ exp 53 := by
      rw [show (53:ℝ) = (53:ℕ)*1 by norm_num, exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 53)
    rw [← exp_nat_mul, show (10:ℕ)*(5.3:ℝ) = 53 by norm_num] at h₁
    exact (not_lt.mpr h₂) h₁
  have hneg : exp (-5.3) ≤ (1:ℝ)/200 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  let z := (source x i)^2/50
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (z-5.3)) (exp_pos (-z)).le
  rw [← exp_add, show -z+(z-5.3) = -5.3 by ring] at h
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
    deriv (deriv (profile m)) x ≤ 0.304 * profile m x +
      0.0004 * (∑ i ∈ Finset.range 19, m i) := by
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
    (h : ∀ v ∈ Icc a b, deriv (deriv (profile m)) v ≤ 0.3105) :
    ConcaveOn ℝ (Icc a b) (fun v => profile m v - 0.3105*v^2/2) := by
  let F := fun v => profile m v - 0.3105*v^2/2
  have h1 (v : ℝ) : HasDerivAt F (deriv (profile m) v - 0.3105*v) v := by
    have hp := (profile_deriv m v).differentiableAt.hasDerivAt
    convert hp.sub ((((hasDerivAt_id' v).pow 2).const_mul 0.3105).div_const 2) using 1
    ring
  have h2 (v : ℝ) : HasDerivAt (deriv F) (deriv (deriv (profile m)) v - 0.3105) v := by
    rw [show deriv F = fun u => deriv (profile m) u - 0.3105*u from funext fun u => (h1 u).deriv]
    simpa using! (profile_deriv2 m v).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' v).const_mul 0.3105)
  exact concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    (fun v _ => (h1 v).differentiableAt.differentiableWithinAt)
    (fun v _ => (h2 v).differentiableAt.differentiableWithinAt)
    (fun v hv => (h2 v).deriv.trans_le (sub_nonpos.mpr (h v hv)))

set_option maxHeartbeats 600000 in
/-- Testing the central state at every vertex cancels the terms linear
in displacement when summed on the symmetric chain. -/
theorem trial_sum_le {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube)
    (x ε : ℝ) : trial B H c x ε 9 ≤ 1 →
    (∑ i ∈ Finset.range 19, trial B H c x ε i) ≤ 166 := by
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
theorem profile_interpolate {m : ℕ → ℝ} {a b l r : ℝ}
    (ha : -(203/160:ℝ) ≤ a) (hb : b ≤ 203/160) (hab : a < b) (hq : b-a ≤ 203/6400)
    (hl : l ≤ 0.772) (hr : r ≤ 0.772) (hle : l ≤ profile m a) (hre : r ≤ profile m b)
    (hn : ∀ i ∈ Finset.range 19, 0 ≤ m i)
    (hm : m 9 ≤ 1 → (∑ i ∈ Finset.range 19, m i) ≤ 166) :
    ∀ x ∈ Icc a b, ((b-x)*l+(x-a)*r)/(b-a) - (0.3105:ℝ)*(x-a)*(b-x)/2 ≤ profile m x := by
  rintro x ⟨hax,hxb⟩
  have hp : 0 < b-a := by linarith
  have hax' : 0 ≤ x-a := by linarith
  have hxb' : 0 ≤ b-x := by linarith
  by_cases hu : profile m x < 0.772
  · have hx : |x| ≤ 203/160 := abs_le.mpr ⟨ha.trans hax,hxb.trans hb⟩
    have hsum := hm (center_le hn hx hu)
    have hc : ∀ v ∈ Icc a b, deriv (deriv (profile m)) v ≤ 0.3105 := by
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
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hle (0.3105*a^2/2)) h1)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hre (0.3105*b^2/2)) h2)
    have e : ((b-x)*l+(x-a)*r)/(b-a) - (0.3105:ℝ)*(x-a)*(b-x)/2 =
        (b-x)/(b-a)*(l-0.3105*a^2/2) + (x-a)/(b-a)*(r-0.3105*b^2/2) + 0.3105*x^2/2 := by
      field_simp
      ring
    rw [e]
    linarith only [eh,h]
  · have hv : ((b-x)*l+(x-a)*r)/(b-a) ≤ 0.772 := by
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hl hxb',mul_le_mul_of_nonneg_left hr hax']
    linarith only [hv,hu,mul_nonneg hax' hxb']

noncomputable def barrier (a b l r x : ℝ) : ℝ :=
  ((b-x)*l+(x-a)*r)/(b-a) - (0.3105:ℝ)*(x-a)*(b-x)/2

theorem barrier_area {a b : ℝ} (hab : a < b) (l r : ℝ) :
    (∫ x in a..b, barrier a b l r x) =
      (b-a)/2*(l+r) - 0.3105*(b-a)^3/12 := by
  let F := fun x : ℝ => ((b*x-x^2/2)*l+(x^2/2-a*x)*r)/(b-a) -
    0.3105*((a+b)*x^2/2 - x^3/3 - a*b*x)/2
  have hd (x : ℝ) : HasDerivAt F (barrier a b l r x) x := by
    unfold F barrier
    have h1 := (hasDerivAt_id' x).const_mul b
    have h2 := ((hasDerivAt_id' x).pow 2).div_const 2
    have h3 := ((hasDerivAt_id' x).pow 3).div_const 3
    have h4 := (((h1.sub h2).mul_const l).add
      ((h2.sub ((hasDerivAt_id' x).const_mul a)).mul_const r)).div_const (b-a)
    have h5 := ((((h2.const_mul (a+b)).sub h3).sub
      ((hasDerivAt_id' x).const_mul (a*b))).const_mul 0.3105).div_const 2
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

theorem sum_barriers (values : ℕ → ℝ) {F : ℝ → ℝ} (hi : Integrable F)
    (h : ∀ j < 80, ∀ x ∈ Icc (knot j) (knot (j+1)),
      barrier (knot j) (knot (j+1)) (values j) (values (j+1)) x ≤ F x) :
    let q := (203:ℝ)/6400
    q/2 * (∑ j ∈ Finset.range 80, (values j + values (j+1))) - 0.3105 * (203/80) * q^2/12 ≤ ∫ x in window, F x := by
  intro q
  have hs (j : ℕ) : knot (j+1) - knot j = q := by unfold knot q; push_cast; ring
  have hi' (j : ℕ) (_hj : j < 80) : IntervalIntegrable F volume (knot j) (knot (j+1)) :=
    hi.intervalIntegrable
  have hsum : (∑ j ∈ Finset.range 80, (q/2*(values j+values (j+1)) - 0.3105*q^3/12)) ≤
      ∫ x in knot 0..knot 80, F x := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals hi']
    refine Finset.sum_le_sum fun j hj => ?_
    have hlt : knot j < knot (j+1) := sub_pos.mp ((hs j).symm ▸ (by unfold q; norm_num : 0 < q))
    have he := barrier_area hlt (values j) (values (j+1))
    rw [hs] at he
    rw [← he]
    apply intervalIntegral.integral_mono_on hlt.le _ hi.intervalIntegrable (h j (Finset.mem_range.mp hj))
    exact Continuous.intervalIntegrable (by unfold barrier; fun_prop) _ _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold window
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num :
    -(203/160:ℝ) ≤ 203/160)]
  rw [show knot 0 = -(203/160:ℝ) by norm_num [knot],
      show knot 80 = (203/160:ℝ) by norm_num [knot]] at hsum
  refine le_trans (le_of_eq ?_) hsum
  unfold q
  push_cast
  ring


theorem weighted_lower (values : ℕ → ℝ) (hv : ∀ j ≤ 80, values j ≤ nodeFloor j) :
    let q := (203:ℝ)/6400
    (q/2 * (∑ j ∈ Finset.range 80, (values j + values (j+1))) -
      0.3105*(203/80)*q^2/12) / (5*√(2*π)) - allowance ≤ controlMinCost (1/25) 5 := by
  intro q
  have he : 0 ≤ allowance := by unfold allowance; positivity
  obtain ⟨c,hc,hi,h⟩ := trial_integral he
  apply le_trans _ h
  apply sub_le_sub_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_barriers values hi
  intro j hj x hx
  have h₁ := hv j (by omega)
  have h₂ := hv (j+1) (by omega)
  have ha : -(203/160:ℝ) ≤ knot j := by unfold knot; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hb : knot (j+1) ≤ 203/160 := by
    have hh : (j:ℝ) < 80 := by exact_mod_cast hj
    unfold knot
    push_cast
    linarith [show (j:ℝ) + 1 ≤ 80 by exact_mod_cast hj]
  have hq : knot (j+1) - knot j = 203/6400 := by unfold knot; push_cast; ring
  exact profile_interpolate ha hb (by linarith) hq.le (h₁.trans (nodeFloor_le _))
    (h₂.trans (nodeFloor_le _)) (h₁.trans (nodeFloor_trial j x hc))
    (h₂.trans (nodeFloor_trial (j+1) x hc))
    (fun i _ => add_nonneg (m_c_nonneg (by norm_num) _ _ _ _) he)
    (trial_sum_le (by norm_num) _ hc x _) x hx

open Rational.Fixed.Small.Potential

theorem margin {T : ℕ → ℕ} (h : Rational.Budget.Close T)
    (hv : ∀ i ≤ 40, Rational.Budget.Valid (T i) (Rational.nodeTables i)) :
    0.15619554276 < controlMinCost (1/25) 5 := by
  have hnodes (i : ℕ) (hi : i ≤ 40) : (Rational.Budget.clippedNode (T i):ℝ) ≤ nodeFloor (40+i) :=
    Rational.Budget.clippedNode_le (Rational.nodeTables_valid i).1 (Rational.nodeTables_valid i).2 (hv i hi)
  have hall (j : ℕ) (hj : j ≤ 80) : (Rational.Budget.reflected T j:ℝ) ≤ nodeFloor j := by
    unfold Rational.Budget.reflected
    have h := hnodes ((40-j)+(j-40)) (by omega)
    rcases le_total j 40 with hj'|hj'
    · rwa [show 40+(40-j+(j-40)) = 80-j by omega, nodeFloor_reflection hj] at h
    · rwa [show 40+(40-j+(j-40)) = j by omega] at h
  have hl := weighted_lower (fun j => (Rational.Budget.reflected T j : ℝ)) hall
  dsimp only at hl
  apply lt_of_lt_of_le _ hl
  have hpi : √(2*π) ≤ 2.506628274631001 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  unfold allowance
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpi (by norm_num : (0:ℝ) ≤ 5)) (by positivity))
  have hc := Rational.Budget.close_sum h
  norm_num at hc ⊢
  linarith only [hc]

theorem improved_lower : 0.15619554276 < controlMinCost (1/25) 5 := by
  apply margin (T := nodeGoal)
  · intro i _
    unfold nodeGoal
    omega
  intro k hk
  interval_cases k
  · exact node_valid 0 Front.K00.complete
  · exact node_valid 1 Front.K01.complete
  · exact node_valid 2 Front.K02.complete
  · exact node_valid 3 Front.K03.complete
  · exact node_valid 4 Front.K04.complete
  · exact node_valid 5 Front.K05.complete
  · exact node_valid 6 Front.K06.complete
  · exact node_valid 7 Front.K07.complete
  · exact node_valid 8 Front.K08.complete
  · exact node_valid 9 Front.K09.complete
  · exact node_valid 10 Front.K10.complete
  · exact node_valid 11 Front.K11.complete
  · exact node_valid 12 Front.K12.complete
  · exact node_valid 13 Front.K13.complete
  · exact node_valid 14 Front.K14.complete
  · exact node_valid 15 Front.K15.complete
  · exact node_valid 16 Front.K16.complete
  · exact node_valid 17 Front.K17.complete
  · exact node_valid 18 Front.K18.complete
  · exact node_valid 19 Front.K19.complete
  · exact node_valid 20 Front.K20.complete
  · exact node_valid 21 Front.K21.complete
  · exact node_valid 22 Front.K22.complete
  · exact node_valid 23 Front.K23.complete
  · exact node_valid 24 Front.K24.complete
  · exact node_valid 25 Front.K25.complete
  · exact node_valid 26 Front.K26.complete
  · exact node_valid 27 Front.K27.complete
  · exact node_valid 28 Front.K28.complete
  · exact node_valid 29 Front.K29.complete
  · exact node_valid 30 Front.K30.complete
  · exact node_valid 31 Front.K31.complete
  · exact node_valid 32 Front.K32.complete
  · exact node_valid 33 Front.K33.complete
  · exact node_valid 34 Front.K34.complete
  · exact node_valid 35 Front.K35.complete
  · exact node_valid 36 Front.K36.complete
  · exact node_valid 37 Front.K37.complete
  · exact node_valid 38 Front.K38.complete
  · exact node_valid 39 Front.K39.complete
  · exact node_valid 40 Front.K40.complete

end Witsenhausen.ChainCertificate.Refined

namespace Witsenhausen
theorem benchmark_sharp_lower : 0.15619554276 < controlMinCost (1/25) 5 :=
  ChainCertificate.Refined.improved_lower

theorem sharp_benchmark :
    0.15619554276 < controlMinCost (1/25) 5 ∧
    controlMinCost (1/25) 5 < 0.16692231010363374877 :=
  ⟨benchmark_sharp_lower,UpperCertificate.benchmark_upper_refined⟩

end Witsenhausen
