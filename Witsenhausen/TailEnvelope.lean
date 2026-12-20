module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section

/-! Tail envelope from numerical bin tests and a clipped incoming penalty. -/
noncomputable section
open MeasureTheory
namespace Witsenhausen.TailEnvelope

def z : ℝ := 57.55
def a : ℝ := 63.55
def d : ℝ := 62.395
def m : ℝ := 54.039
def D : ℝ := 25 + 1 / 0.99
def left (i : Fin 116) : ℝ := d + (i.val : ℝ) / 100
def cut : ℝ := (a * Real.sqrt D + 5 * m) / (Real.sqrt D + 5)
def incoming (x : ℝ) := (x - m)^2 / D
def outgoing (x : ℝ) := (x - a)^2 / 25

theorem cover {t : ℝ} (ht : d ≤ t) (ha : t < a) :
    ∃ i : Fin 116, left i ≤ t ∧ t < left i + 0.01 := by
  have h : 0 ≤ 100 * (t - d) := by linarith
  have hi : ⌊100 * (t - d)⌋₊ < 116 := by
    apply (Nat.floor_lt h).mpr
    norm_num [a, d] at ha ⊢
    linarith
  refine ⟨⟨_, hi⟩, ?_⟩
  change d + (⌊100 * (t - d)⌋₊ : ℝ) / 100 ≤ t ∧
      t < d + (⌊100 * (t - d)⌋₊ : ℝ) / 100 + 0.01
  constructor
  · linarith [Nat.floor_le h]
  · linarith [Nat.lt_floor_add_one (100 * (t - d))]

theorem incoming_bound {x t q : ℝ} (hx : z ≤ x)
    (hq : 0.99 * (max (t - m) 0)^2 ≤ q) :
    incoming x ≤ (x - t)^2 / 25 + q := by
  have hxm : m ≤ x := le_trans (by norm_num [m, z]) hx
  unfold incoming D
  rcases le_total m t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)] at hq
    norm_num at hq ⊢
    linarith only [hq, sq_nonneg (4 * (x - t) - 99 * (t - m))]
  · rw [max_eq_right (sub_nonpos.mpr h)] at hq
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hxm) (sub_le_sub_left h x) 2
    norm_num at hq ⊢
    linarith only [hq, hsq, sq_nonneg (x - m)]

/-- The left source endpoint controls every point, even if t < x. -/
theorem outgoing_bound {x t q : ℝ} (hx : z ≤ x) (hxa : x ≤ a)
    (ht : d ≤ t) (hq : 0 ≤ q) (L : Fin 116 → ℝ)
    (test : ∀ i, (a - z)^2 ≤ (left i - z)^2 + 25 * L i)
    (cost : ∀ i, left i ≤ t → t < left i + 0.01 → L i ≤ q) :
    outgoing x ≤ (x - t)^2 / 25 + q := by
  unfold outgoing
  by_cases h : t < a
  · obtain ⟨i, hi, hu⟩ := cover ht h
    have hl : z ≤ left i := by
      have hn : 0 ≤ (i.val : ℝ) := by positivity
      unfold left d z
      linarith
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_right hi z) 2
    have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)
    linarith only [test i, cost i hi hu, hs, hp]
  · have hs := pow_le_pow_left₀ (sub_nonneg.mpr hxa)
        (sub_le_sub_right (le_of_not_gt h) x) 2
    linarith only [hs, hq]

theorem envelope {x t q : ℝ} (hx : z ≤ x) (hxa : x ≤ a)
    (hq : 0 ≤ q) (L : Fin 116 → ℝ)
    (test : ∀ i, (a - z)^2 ≤ (left i - z)^2 + 25 * L i)
    (branch : 0.99 * (max (t - m) 0)^2 ≤ q ∨
      (d ≤ t ∧ ∀ i, left i ≤ t → t < left i + 0.01 → L i ≤ q)) :
    min (incoming x) (outgoing x) ≤ (x - t)^2 / 25 + q := by
  rcases branch with h | ⟨ht, hc⟩
  · exact (min_le_left _ _).trans (incoming_bound hx h)
  · exact (min_le_right _ _).trans (outgoing_bound hx hxa ht hq L test hc)

theorem cut_range : z ≤ cut ∧ cut ≤ a := by
  have h : 0 < Real.sqrt D + 5 := by positivity
  have hD : (Real.sqrt D)^2 = D := Real.sq_sqrt (by norm_num [D])
  have hs : 5 ≤ Real.sqrt D := by
    nlinarith [Real.sqrt_nonneg D, show 25 ≤ D by norm_num [D]]
  unfold cut
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold z a m
  constructor <;> linarith

theorem crossing : incoming cut = outgoing cut := by
  have hd : 0 < D := by norm_num [D]
  have h : 0 < Real.sqrt D + 5 := by positivity
  have e : cut * (Real.sqrt D + 5) = a * Real.sqrt D + 5 * m :=
    div_mul_cancel₀ _ h.ne'
  have f : 5 * (cut - m) = (a - cut) * Real.sqrt D := by linarith only [e]
  have g := congrArg (fun y : ℝ => y^2) f
  change (5 * (cut - m))^2 = ((a - cut) * Real.sqrt D)^2 at g
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le] at g
  unfold incoming outgoing
  apply (div_eq_div_iff hd.ne' (by norm_num : (25 : ℝ) ≠ 0)).mpr
  linarith only [g]

theorem ordering {u v : ℝ} (hu : z ≤ u) (huv : u ≤ v) (hv : v ≤ a) :
    incoming u ≤ incoming v ∧ outgoing v ≤ outgoing u := by
  have hm : m ≤ u := le_trans (by norm_num [m, z]) hu
  constructor
  · unfold incoming
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hm) (sub_le_sub_right huv m) 2) (by norm_num [D])
  · unfold outgoing
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left huv a) 2
    linarith only [hs]

def charge (p Q : ℝ → ℝ) (u v b : ℝ) : ℝ :=
  (25 + b^2) * (Q u - Q v) +
    25 * ((u - 2*b) * p u - (v - 2*b) * p v)

/-- Survival Q and density p are in source units. -/
theorem charge_integral (p Q : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (-x * p x / 25) x)
    (hQ : ∀ x, HasDerivAt Q (-p x) x) (u v b w : ℝ) :
    (∫ x in u..v, (x - b)^2 / w * p x) = charge p Q u v b / w := by
  let F : ℝ → ℝ := fun x => ((25 + b^2) * Q x + 25 * ((x - 2*b) * p x)) / w
  have hF : ∀ x, HasDerivAt F (-((x - b)^2 / w * p x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t - 2*b) 1 x := by
      simpa only [Pi.sub_def, sub_zero] using (hasDerivAt_id' x).sub (hasDerivAt_const x (2*b))
    have h2 := (((hQ x).const_mul (25 + b^2)).add
      ((h1.mul (hp x)).const_mul 25)).div_const w
    unfold F
    convert h2 using 1
    ring
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hi : IntervalIntegrable (fun x => (x - b)^2 / w * p x) volume u v :=
    (show Continuous (fun x => (x - b)^2 / w * p x) by fun_prop).intervalIntegrable u v
  have he : (∫ x in u..v, (x - b)^2 / w * p x) = (-F v) - (-F u) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -F x) _ hi
    intro x _
    simpa only [Pi.neg_def, neg_neg] using (hF x).neg
  rw [he]
  unfold F charge
  ring


/-- Integral formula for the minimum of the two cost curves. -/
theorem integrated (p Q : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (-x * p x / 25) x)
    (hQ : ∀ x, HasDerivAt Q (-p x) x) :
    (∫ x in z..a, min (incoming x) (outgoing x) * p x) =
      charge p Q z cut m / D + charge p Q cut a a / 25 := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have h : Continuous (fun x => min (incoming x) (outgoing x) * p x) := by
    unfold incoming outgoing
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable z cut) (h.intervalIntegrable cut a),
    ← charge_integral p Q hp hQ z cut m D, ← charge_integral p Q hp hQ cut a a 25]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le cut_range.1]
    intro x hx
    have hh := ordering hx.1 hx.2 cut_range.2
    exact congrArg (· * p x) (min_eq_left (hh.1.trans (crossing.le.trans hh.2)))
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le cut_range.2]
    intro x hx
    have hh := ordering cut_range.1 hx.1 hx.2
    exact congrArg (· * p x) (min_eq_right (hh.2.trans (crossing.ge.trans hh.1)))

/-- One-sided tail bound assuming per-action penalties and the 116 bin tests. -/
theorem oneSided (p Q s q : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (-x * p x / 25) x)
    (hQ : ∀ x, HasDerivAt Q (-p x) x)
    (hn : ∀ x, 0 ≤ p x) (L : Fin 116 → ℝ)
    (test : ∀ i, (a - z)^2 ≤ (left i - z)^2 + 25 * L i)
    (risk : ∀ x ∈ Set.Ioo z a, 0 ≤ q x ∧
      (0.99 * (max (s x - m) 0)^2 ≤ q x ∨
      (d ≤ s x ∧ ∀ i, left i ≤ s x → s x < left i + 0.01 → L i ≤ q x)))
    (hi : IntervalIntegrable (fun x => ((x - s x)^2 / 25 + q x) * p x) volume z a) :
    charge p Q z cut m / D + charge p Q cut a a / 25 ≤
      ∫ x in z..a, ((x - s x)^2 / 25 + q x) * p x := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have h : Continuous (fun x => min (incoming x) (outgoing x) * p x) := by
    unfold incoming outgoing
    fun_prop
  rw [← integrated p Q hp hQ]
  apply intervalIntegral.integral_mono_on_of_le_Ioo
    (cut_range.1.trans cut_range.2) (h.intervalIntegrable z a) hi
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (envelope hx.1.le hx.2.le (risk x hx).1 L test (risk x hx).2) (hn x)

#print axioms oneSided

end Witsenhausen.TailEnvelope
