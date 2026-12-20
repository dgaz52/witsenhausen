module
public import Witsenhausen.BenchmarkBins
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

namespace Encoder

/-! The seven positive benchmark branches in the degree-four Legendre
basis, with odd reflection and zero at the origin and outside the grid.
Coefficients are in units of 10⁻⁸ and centers in units of 1/16. -/

structure Branch where
  lo : ℝ
  hi : ℝ
  center : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

noncomputable def Branch.coordinate (P : Branch) (x : ℝ) :=
  (2*x-P.lo-P.hi)/(P.hi-P.lo)

noncomputable def Branch.legendre (P : Branch) (r : ℝ) :=
  (P.a + P.b*r + P.c*(3*r^2-1)/2 + P.d*(5*r^3-3*r)/2 +
    P.e*(35*r^4-30*r^2+3)/8)/10^8

noncomputable def Branch.value (P : Branch) (x : ℝ) :=
  P.legendre (P.coordinate x)

def Branch.valid (P : Branch) : Prop :=
  P.lo < P.hi ∧ |P.center/16| ≤ 39 ∧
    |8*P.a-4*P.c+3*P.e-50000000*P.center| + |8*P.b-12*P.d| +
      |12*P.c-30*P.e| + |20*P.d| + |35*P.e| ≤ 150000000

lemma Branch.near {P : Branch} (hv : P.valid) {x : ℝ} (hl : P.lo ≤ x) (hu : x ≤ P.hi) :
    |P.center/16-P.value x| ≤ 3/16 := by
  let r := P.coordinate x
  have hd : 0 < P.hi-P.lo := sub_pos.mpr hv.1
  have hr : |r| ≤ 1 := by
    unfold r coordinate
    rw [abs_le,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor <;> linarith
  have hpow (A : ℝ) (n : ℕ) : |A*r^n| ≤ |A| := by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)
  let A := 8*P.a-4*P.c+3*P.e-50000000*P.center
  let B := 8*P.b-12*P.d
  let C := 12*P.c-30*P.e
  let D := 20*P.d
  let E := 35*P.e
  have ht : |A+B*r^1+C*r^2+D*r^3+E*r^4| ≤ |A|+|B|+|C|+|D|+|E| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add le_rfl (hpow B 1))) (hpow C 2)))
        (hpow D 3))) (hpow E 4))
  have he : P.value x - P.center/16 =
      (A+B*r^1+C*r^2+D*r^3+E*r^4)/800000000 := by
    unfold value legendre A B C D E r
    ring
  rw [abs_sub_comm,he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<800000000)]
  linarith only [ht.trans hv.2.2]

lemma Branch.bounds {P : Branch} (hv : P.valid) {x : ℝ} (hl : P.lo ≤ x) (hu : x ≤ P.hi) :
    |P.value x| ≤ 40 ∧ |P.center/16-P.value x| ≤ 3/16 := by
  have h := Branch.near hv hl hu
  refine ⟨?_,h⟩
  have h' := abs_sub_abs_le_abs_sub (P.value x) (P.center/16)
  rw [abs_sub_comm (P.value x)] at h'
  linarith [hv.2.1]

noncomputable def branch0 : Branch :=
  ⟨0, 3.2946246, 1, 5850005, 5848339, -2080, -412, 2⟩

lemma valid0 : branch0.valid := by norm_num [Branch.valid,branch0]

noncomputable def branch1 : Branch :=
  ⟨3.2946246, 9.9636103, 105, 656806624, 11701177, 53132, -2945, -81⟩

lemma valid1 : branch1.valid := by norm_num [Branch.valid,branch1]

noncomputable def branch2 : Branch :=
  ⟨9.9636103, 16.8723171, 213, 1331217637, 11771286, 99687, -2284, -129⟩

lemma valid2 : branch2.valid := by norm_num [Branch.valid,branch2]

noncomputable def branch3 : Branch :=
  ⟨16.8723171, 24.1688412, 326, 2038703116, 12005414, 142475, -1983, -174⟩

lemma valid3 : branch3.valid := by norm_num [Branch.valid,branch3]

noncomputable def branch4 : Branch :=
  ⟨24.1688412, 31.9720151, 447, 2791859569, 12424115, 188925, -2084, -251⟩

lemma valid4 : branch4.valid := by norm_num [Branch.valid,branch4]

noncomputable def branch5 : Branch :=
  ⟨31.9720151, 37, 575, 3595235249, 7596259, 89014, -269, -48⟩

lemma valid5 : branch5.valid := by norm_num [Branch.valid,branch5]

noncomputable def branch6 : Branch :=
  ⟨37, 40, 576, 3600000000, 0, 0, 0, 0⟩

lemma valid6 : branch6.valid := by norm_num [Branch.valid,branch6]

noncomputable def select (x : ℝ) : Branch :=
  if x ≤ 3.2946246 then branch0 else
  if x ≤ 9.9636103 then branch1 else
  if x ≤ 16.8723171 then branch2 else
  if x ≤ 24.1688412 then branch3 else
  if x ≤ 31.9720151 then branch4 else
  if x ≤ 37 then branch5 else
  branch6

lemma select_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 40) :
    |(select x).value x| ≤ 40 ∧ |(select x).center/16-(select x).value x| ≤ 3/16 := by
  unfold select
  split_ifs
  · apply Branch.bounds valid0 <;> unfold branch0 <;> dsimp <;> linarith
  · apply Branch.bounds valid1 <;> unfold branch1 <;> dsimp <;> linarith
  · apply Branch.bounds valid2 <;> unfold branch2 <;> dsimp <;> linarith
  · apply Branch.bounds valid3 <;> unfold branch3 <;> dsimp <;> linarith
  · apply Branch.bounds valid4 <;> unfold branch4 <;> dsimp <;> linarith
  · apply Branch.bounds valid5 <;> unfold branch5 <;> dsimp <;> linarith
  · apply Branch.bounds valid6 <;> unfold branch6 <;> dsimp <;> linarith

private lemma select_measurable (F : Branch → ℝ → ℝ) (hF : ∀ P, Measurable (F P)) :
    Measurable (fun x => F (select x) x) := by
  unfold select
  have aux (p : Prop) [Decidable p] (A B : Branch) (x : ℝ) :
      F (if p then A else B) x = if p then F A x else F B x := by split <;> rfl
  simp only [aux]
  repeat' first | exact hF _ | apply Measurable.ite (measurableSet_le measurable_id measurable_const)

noncomputable def oddExtension (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 40 then if x = 0 then 0 else if 0 < x then F x else -F (-x) else 0

noncomputable def state := oddExtension (fun x => (select x).value x)

noncomputable def center := oddExtension (fun x => (select x).center)

private lemma extension_measurable {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (oddExtension F) := by
  unfold oddExtension
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        hF (hF.comp measurable_id.neg).neg)) measurable_const

theorem state_measurable : Measurable state := by
  refine extension_measurable (select_measurable Branch.value ?_)
  intro P
  unfold Branch.value Branch.legendre Branch.coordinate
  fun_prop

theorem center_measurable : Measurable center :=
  extension_measurable (select_measurable (fun P _ => P.center) (fun _ => measurable_const))

theorem state_zero (x : ℝ) (hx : 40 < |x|) : state x = 0 := by
  simp [state,oddExtension,hx.not_ge]

theorem state_bounds (x : ℝ) : |state x| ≤ 40 ∧ |center x/16-state x| ≤ 3/16 := by
  unfold state center oddExtension
  by_cases hx : |x| ≤ 40
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hz : x = 0
    · norm_num [hz]
    rw [ite_eq_right hz, ite_eq_right hz]
    rcases lt_or_gt_of_ne hz with h|h
    · rw [ite_eq_right h.not_gt,ite_eq_right h.not_gt,abs_neg,
        show -(select (-x)).center/16 - -(select (-x)).value (-x) =
          -((select (-x)).center/16-(select (-x)).value (-x)) by ring, abs_neg]
      exact select_bounds (by linarith) (by linarith [(abs_le.mp hx).1])
    · rw [ite_eq_left h,ite_eq_left h]
      exact select_bounds h.le (abs_le.mp hx).2
  · norm_num [hx]

/-- The actual benchmark encoder satisfies the hypotheses of the
finite-bin estimate for every measurable bounded raw decoder. -/
theorem upper {g : ℝ → ℝ} {L : ℝ} (hg : Measurable g) (hL : ∀ y, |g y| ≤ L) :
    controlMinCost (1/25) 5 ≤
      (∫ x in Icc (-40:ℝ) 40, sourceDensity x * effort state x) +
      (∑ j ∈ binIndex, ∫ x in Icc (-40:ℝ) 40 ∩ matching center j, sourceDensity x *
        ∫ y in observationBin j, gaussianPDFReal 0 1 (y-state x) * (state x-g y)^2) + 4/10^12 :=
  benchmark_bins state_measurable hg center_measurable (fun x => (state_bounds x).1)
    hL state_zero (fun x _ => (state_bounds x).2)

end Encoder
end UpperCertificate
end Witsenhausen

