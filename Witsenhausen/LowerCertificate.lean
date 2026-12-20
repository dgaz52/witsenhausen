module
public import Witsenhausen.BenchmarkTightening
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

/-!
# Lower bounds for a finite ordered chain

The weights can include both the source masses and the likelihood at a
fixed observation. The bounds hold for every value of the decoder.
-/

namespace ChainCertificate

noncomputable def gap (s : ℕ → ℝ) (k : ℕ) := s (k+1) - s k

private noncomputable def piece (s : ℕ → ℝ) (i j k : ℕ) : ℝ :=
  (if i ≤ k ∧ k < j then gap s k ^ 2 else 0) +
  (if i < k ∧ k < j then 2 * gap s (k-1) * gap s k else 0)

private lemma backwards {i j : ℕ} (h : j ≤ i) (s : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, piece s i j k = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  simp [piece, show ¬(i ≤ k ∧ k < j) by omega, show ¬(i < k ∧ k < j) by omega]

private lemma chain_le (s : ℕ → ℝ) (hs : Monotone s) (i j n : ℕ) :
    ∑ k ∈ Finset.range n, piece s i j k ≤ (s (min j n) - s i)^2 := by
  induction n with
  | zero => simp [sq_nonneg]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hj : j ≤ n
    · simp [piece, hj, Nat.not_lt.mpr hj, min_eq_left (show j ≤ n+1 by omega)] at ih ⊢
      exact ih
    rw [min_eq_right (show n ≤ j by omega)] at ih
    rw [min_eq_right (show n+1 ≤ j by omega)]
    by_cases hi : i ≤ n
    · have hgap : 0 ≤ s (n+1) - s n := sub_nonneg.mpr (hs (by omega))
      rcases hi.eq_or_lt with h|h
      · subst i
        simp [piece, gap, show n < j by omega] at ih ⊢
        linarith
      · have hpre : 0 ≤ s (n-1) - s i := sub_nonneg.mpr (hs (by omega))
        rw [piece, ite_eq_left ⟨hi,by omega⟩, ite_eq_left ⟨h,by omega⟩, gap, gap,
          show n-1+1 = n by omega]
        nlinarith only [ih, mul_nonneg hgap hpre]
    · rw [Finset.sum_eq_zero (fun k hk => by
        have := Finset.mem_range.mp hk
        simp [piece, show ¬(i ≤ k ∧ k < j) by omega, show ¬(i < k ∧ k < j) by omega])]
      simp [piece, hi, show ¬i < n by omega, sq_nonneg]

private lemma pieces_le (s : ℕ → ℝ) (hs : Monotone s) (i j n : ℕ) :
    (∑ k ∈ Finset.range n, piece s i j k) + (∑ k ∈ Finset.range n, piece s j i k)
      ≤ (s j - s i)^2 := by
  have forward (a b : ℕ) (h : a ≤ b) :
      ∑ k ∈ Finset.range n, piece s a b k ≤ (s b - s a)^2 := by
    by_cases han : a ≤ n
    · exact (chain_le s hs a b n).trans (pow_le_pow_left₀
        (sub_nonneg.mpr (hs (le_min h han))) (sub_le_sub_right (hs (min_le_left _ _)) _) 2)
    · apply le_trans _ (sq_nonneg _)
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro k hk
      have := Finset.mem_range.mp hk
      simp [piece, show ¬(a ≤ k ∧ k < b) by omega, show ¬(a < k ∧ k < b) by omega]
  rcases le_total i j with h|h
  · rw [backwards h, add_zero]
    exact forward _ _ h
  · rw [backwards h, zero_add, sub_sq_comm]
    exact forward _ _ h

private lemma variance (I : Finset ℕ) (w s : ℕ → ℝ) (y : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, w i * w j * (s j - s i)^2) ≤
      2 * (∑ i ∈ I, w i) * (∑ i ∈ I, w i * (s i-y)^2) := by
  have h (i j : ℕ) : w i * w j * (s j - s i)^2 =
      w i * (w j * (s j-y)^2) + (w i * (s i-y)^2) * w j -
      (w i * (s i-y)) * (w j * (s j-y)) - (w i * (s i-y)) * (w j * (s j-y)) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i ∈ I, w i * (s i-y))]

noncomputable def left (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ I, if i ≤ k then w i else 0

noncomputable def prior (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ I, if i < k then w i else 0

noncomputable def right (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ I, if k < i then w i else 0

noncomputable def link (I : Finset ℕ) (w s : ℕ → ℝ) (k : ℕ) :=
  (left I w k * right I w k) * gap s k ^ 2 +
    (prior I w k * right I w k) * (2 * gap s (k-1) * gap s k)

private lemma link_eq (I : Finset ℕ) (w s : ℕ → ℝ) (k : ℕ) :
    link I w s k = ∑ i ∈ I, ∑ j ∈ I, w i * w j * piece s i j k := by
  unfold link left prior right
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold piece
  by_cases h : k < i <;> by_cases h' : j ≤ k <;> by_cases h'' : j < k <;>
    simp [h, h', h'', mul_add]

/-- The pointwise lower estimate for the decoder, retaining all main links
and the neighboring cross terms. It holds also at zero total mass. -/
theorem chain_variance (I : Finset ℕ) (w s : ℕ → ℝ) (y : ℝ) (n : ℕ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : Monotone s) :
    (∑ k ∈ Finset.range n, link I w s k) ≤
      (∑ i ∈ I, w i) * (∑ i ∈ I, w i * (s i-y)^2) := by
  let P (i j : ℕ) := w i * w j * ∑ k ∈ Finset.range n, piece s i j k
  have eq : (∑ k ∈ Finset.range n, link I w s k) = ∑ i ∈ I, ∑ j ∈ I, P i j := by
    simp_rw [link_eq, P, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have bound : (∑ i ∈ I, ∑ j ∈ I, (P i j + P j i)) ≤
      2 * (∑ i ∈ I, w i) * (∑ i ∈ I, w i * (s i-y)^2) := by
    apply le_trans _ (variance I w s y)
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    unfold P
    rw [mul_comm (w j) (w i), ← mul_add]
    exact mul_le_mul_of_nonneg_left (pieces_le s hs i j n) (mul_nonneg (hw i hi) (hw j hj))
  simp only [Finset.sum_add_distrib] at bound
  rw [Finset.sum_comm (f := fun i j => P j i)] at bound
  rw [eq]
  linarith only [bound]

/-- Contribution to a link from two groups of outer observations,
with mass `a` between the groups. -/
noncomputable def coeff (x a y : ℝ) := x*y/(x+a+y)

lemma coeff_mono {x y X Y a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hxX : x ≤ X) (hyY : y ≤ Y) : coeff x a y ≤ coeff X a Y := by
  have hX := hx.trans hxX
  have hY := hy.trans hyY
  unfold coeff
  by_cases h : x+a+y = 0
  · rw [h, div_zero]
    positivity
  have hs : 0 < x+a+y := lt_of_le_of_ne (add_nonneg (add_nonneg hx ha) hy) (Ne.symm h)
  apply (div_le_div_iff₀ hs (by linarith : 0 < X+a+Y)).mpr
  nlinarith only [mul_nonneg (mul_nonneg hx hX) (sub_nonneg.mpr hyY),
    mul_nonneg (mul_nonneg hy hY) (sub_nonneg.mpr hxX),
    mul_le_mul_of_nonneg_left (mul_le_mul hxX hyY hy hX) ha]

noncomputable def mass (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  if k ∈ I then w k else 0

private lemma mass_nonneg {I : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (k : ℕ) :
    0 ≤ mass I w k := by
  unfold mass
  split <;> simp_all

private lemma prior_step (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    prior I w k + mass I w k = left I w k := by
  unfold prior mass left
  rw [← Finset.sum_ite_eq' I k w, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i k with h|h|h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

private lemma split_mass (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    left I w k + right I w k = ∑ i ∈ I, w i := by
  unfold left right
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ k <;> simp [h, lt_iff_not_ge]

private lemma step_right (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    right I w k = mass I w (k+1) + right I w (k+1) := by
  have he : prior I w (k+1) = left I w k := by simp [prior,left]
  linarith only [he, prior_step I w (k+1), split_mass I w k, split_mass I w (k+1)]

noncomputable def previous (I : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  if k = 0 then 0 else mass I w (k-1)

private lemma prior_ge {I : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (k : ℕ) :
    previous I w k ≤ prior I w k := by
  have hp (j : ℕ) : 0 ≤ prior I w j := by
    unfold prior
    exact Finset.sum_nonneg fun i hi => by split <;> first | exact hw i hi | exact le_rfl
  cases k with
  | zero => simpa [previous] using hp 0
  | succ k =>
    have he : prior I w (k+1) = left I w k := by simp [prior,left]
    rw [he, ← prior_step]
    simpa [previous] using le_add_of_nonneg_left (a := mass I w k) (hp k)

private lemma right_ge {I : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (k : ℕ) :
    mass I w (k+1) + mass I w (k+2) ≤ right I w k := by
  rw [step_right I w k, step_right I w (k+1)]
  refine add_le_add le_rfl (le_add_of_nonneg_right ?_)
  unfold right
  exact Finset.sum_nonneg fun i hi => by split <;> first | exact hw i hi | exact le_rfl

/-- The local lower charge uses only the four masses at indices
`k-1,k,k+1,k+2`, with zero for a missing neighbor. -/
noncomputable def localCharge (I : Finset ℕ) (w s : ℕ → ℝ) (k : ℕ) :=
  let U := previous I w k
  let A := mass I w k
  let B := mass I w (k+1)
  let R := mass I w (k+2)
  coeff (A+U) 0 (B+R) * gap s k ^ 2 + coeff U A B * (2 * gap s (k-1) * gap s k)

private lemma charge_le {I : Finset ℕ} {w s : ℕ → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : Monotone s) (k : ℕ) :
    localCharge I w s k ≤ link I w s k / (∑ i ∈ I, w i) := by
  have hu : 0 ≤ previous I w k := by
    unfold previous
    split
    · exact le_rfl
    · exact mass_nonneg hw _
  have ha := mass_nonneg hw k
  have hb := mass_nonneg hw (k+1)
  have hr := mass_nonneg hw (k+2)
  have h1 := coeff_mono (add_nonneg ha hu) le_rfl (add_nonneg hb hr)
    (show mass I w k + previous I w k ≤ left I w k by
      rw [add_comm, ← prior_step]
      exact add_le_add (prior_ge hw k) le_rfl) (right_ge hw k)
  have h2 := coeff_mono hu ha hb (prior_ge hw k)
    ((le_add_of_nonneg_right hr).trans (right_ge hw k))
  unfold coeff at h1 h2
  rw [add_zero (left _ _ _), split_mass] at h1
  rw [prior_step, split_mass] at h2
  have hg (i : ℕ) : 0 ≤ gap s i := sub_nonneg.mpr (hs (by omega))
  unfold localCharge link coeff
  rw [add_div, mul_div_right_comm, mul_div_right_comm (prior I w k * _)]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg (by norm_num) (hg _)) (hg _)))

/-- Local four-point decoder lower bound for arbitrary ordered states,
nonnegative weights of positive total mass, and any decoder output. -/
theorem four_point (I : Finset ℕ) (w s : ℕ → ℝ) (y : ℝ) (n : ℕ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hm : 0 < ∑ i ∈ I, w i) (hs : Monotone s) :
    (∑ k ∈ Finset.range n, localCharge I w s k) ≤ ∑ i ∈ I, w i * (s i-y)^2 := by
  refine (Finset.sum_le_sum (s := Finset.range n) fun k _ => charge_le hw hs k).trans ?_
  rw [← Finset.sum_div, div_le_iff₀ hm, mul_comm]
  exact chain_variance I w s y n hw hs

set_option maxHeartbeats 1000000 in
/-- Exact decomposition of the four-neighbor square coefficient.
The central masses are positive and the outer ones can vanish. -/
theorem correction_identity {A B U R : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : 0 ≤ U) (hr : 0 ≤ R) :
    let H := A + B
    coeff (A+U) 0 (B+R) = coeff A 0 B + U*B^2/(H*(H+U)) + R*A^2/(H*(H+R)) +
      U*R*(2*A*B*H + U*B*(B+2*A) + R*A*(A+2*B) + U*R*H) /
        (H*(H+U)*(H+R)*(H+U+R)) := by
  intro H
  unfold coeff
  rw [add_zero, add_zero, show A+U+(B+R) = H+U+R by unfold H; ring]
  have hh : 0 < H := add_pos ha hb
  change (A+U)*(B+R)/(H+U+R) = A*B/H + U*B^2/(H*(H+U)) + R*A^2/(H*(H+R)) +
    U*R*(2*A*B*H + U*B*(B+2*A) + R*A*(A+2*B) + U*R*H)/(H*(H+U)*(H+R)*(H+U+R))
  field_simp
  unfold H
  ring



private lemma translate (f : ℝ → ℝ) (hf : Integrable f stdGauss) (d : ℝ) :
    Integrable (fun v => f (d+v) * gaussianPDFReal 0 1 (d+v)) ∧
    (∫ v, f (d+v) * gaussianPDFReal 0 1 (d+v)) = ∫ v, f v ∂stdGauss := by
  rw [stdGauss_eq_withDensity, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hf
  rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _),
    smul_eq_mul] at hf ⊢
  refine ⟨hf.comp_add_left d, ?_⟩
  simpa only [mul_comm] using integral_add_left_eq_self (μ := volume)
    (fun x => f x * gaussianPDFReal 0 1 x) d


noncomputable def likelihood (w s : ℕ → ℝ) (y : ℝ) (i : ℕ) :=
  w i * gaussianPDFReal 0 1 (y - s i)

noncomputable def fourDensity (I : Finset ℕ) (w s : ℕ → ℝ) (n : ℕ) (y : ℝ) :=
  ∑ k ∈ Finset.range n, localCharge I (likelihood w s y) s k

private lemma term_integral (w t : ℝ) (g : ℝ → ℝ)
    (hg : Integrable (fun v => (t - g (t+v))^2) stdGauss) :
    Integrable (fun y => w * gaussianPDFReal 0 1 (y-t) * (t - g y)^2) ∧
    (∫ y, w * gaussianPDFReal 0 1 (y-t) * (t - g y)^2) =
      w * ∫ v, (t - g (t+v))^2 ∂stdGauss := by
  obtain ⟨hi,he⟩ := translate _ hg (-t)
  have eq : (fun y => w * gaussianPDFReal 0 1 (y-t) * (t - g y)^2) =
      fun y => w * ((t - g (t + (-t+y)))^2 * gaussianPDFReal 0 1 (-t+y)) := by
    funext y
    rw [show t + (-t+y) = y by ring, show -t+y = y-t by ring]
    ring
  rw [eq, integral_const_mul, he]
  exact ⟨hi.const_mul w,rfl⟩

private lemma four_measurable (I : Finset ℕ) (w s : ℕ → ℝ) (n : ℕ) :
    Measurable (fourDensity I w s n) := by
  have hl (k : ℕ) : Measurable (fun y => likelihood w s y k) :=
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp
      (measurable_id.sub measurable_const))
  have hm (k : ℕ) : Measurable (fun y => mass I (likelihood w s y) k) := by
    unfold mass
    by_cases h : k ∈ I
    · simpa [h] using hl k
    · simp [h]
  have hp (k : ℕ) : Measurable (fun y => previous I (likelihood w s y) k) := by
    unfold previous
    by_cases h : k = 0
    · simp [h]
    · simpa [h] using hm (k-1)
  unfold fourDensity
  refine Finset.measurable_sum _ fun k _ => ?_
  have hA := hm k
  have hB := hm (k+1)
  have hR := hm (k+2)
  have hU := hp k
  simp only [localCharge, coeff]
  fun_prop

private lemma four_nonneg {I : Finset ℕ} {w s : ℕ → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : Monotone s) (n : ℕ) (y : ℝ) : 0 ≤ fourDensity I w s n y := by
  have hl : ∀ i ∈ I, 0 ≤ likelihood w s y i := fun i hi =>
    mul_nonneg (hw i hi) (gaussianPDFReal_nonneg _ _ _)
  apply Finset.sum_nonneg
  intro k _
  have hu : 0 ≤ previous I (likelihood w s y) k := by
    unfold previous
    split
    · exact le_rfl
    · exact mass_nonneg hl _
  have ha := mass_nonneg hl k
  have hb := mass_nonneg hl (k+1)
  have hr := mass_nonneg hl (k+2)
  have hg (i : ℕ) : 0 ≤ gap s i := sub_nonneg.mpr (hs (by omega))
  have hg1 := hg (k-1)
  have hg2 := hg k
  unfold localCharge coeff
  dsimp
  positivity

/-- The four-point lower density is genuinely integrable and its integral is
a lower bound for the second-stage risk of any decoder on the finite chain. -/
theorem integrated (I : Finset ℕ) (w s : ℕ → ℝ) (n : ℕ) (g : ℝ → ℝ)
    (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) (hs : Monotone s)
    (hg : ∀ i ∈ I, Integrable (fun v => (s i - g (s i+v))^2) stdGauss) :
    Integrable (fourDensity I w s n) ∧
    (∫ y, fourDensity I w s n y) ≤ ∑ i ∈ I, w i * ∫ v, (s i - g (s i+v))^2 ∂stdGauss := by
  let D := fun i y => likelihood w s y i * (s i - g y)^2
  have hi : ∀ i ∈ I, Integrable (D i) := fun i hi =>
    (term_integral (w i) (s i) g (hg i hi)).1
  have hm (y : ℝ) : fourDensity I w s n y ≤ ∑ i ∈ I, D i y := by
    have hp : ∀ i ∈ I, 0 < likelihood w s y i := fun i hi =>
      mul_pos (hw i hi) (gaussianPDFReal_pos _ _ _ one_ne_zero)
    exact four_point I _ s (g y) n (fun i hi => (hp i hi).le) (Finset.sum_pos hp hI) hs
  have hd := integrable_finsetSum I hi
  have ht : Integrable (fourDensity I w s n) := by
    refine hd.mono' (four_measurable _ _ _ _).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (four_nonneg (fun i hi => (hw i hi).le) hs n y)]
    exact hm y
  refine ⟨ht,(integral_mono ht hd hm).trans_eq ?_⟩
  rw [integral_finsetSum I hi]
  exact Finset.sum_congr rfl fun i hi => (term_integral (w i) (s i) g (hg i hi)).2
private lemma riskInt {B H : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : c ∈ CodeCube) (t : ℝ) :
    Integrable (fun v => (t - g_c B H c (t + v)) ^ 2) stdGauss := by
  have hcont : Continuous (fun v : ℝ => (t - g_c B H c (t + v)) ^ 2) :=
    (continuous_const.sub ((continuous_g_c_in_y B H hc).comp (continuous_const.add continuous_id))).pow 2
  have hmaj : Integrable (fun v : ℝ => 2 * (3 * |t| + B) ^ 2 + 8 * v ^ 2) stdGauss :=
    (integrable_const _).add (integrable_sq_stdGauss.const_mul 8)
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact risk_integrand_le_majorant hB (abs_nonneg t) H c le_rfl v


noncomputable def source (r : ℝ) (i : ℕ) : ℝ := r + ((i:ℝ) - 9) * (203/80)
noncomputable def weight (r : ℝ) (i : ℕ) : ℝ := exp (-(source r i)^2/50)

/-- The nineteen-point chain at any residue, with no assumptions on a
numerical certificate or on the optimality of the code. -/
theorem nineteen {B : ℝ} (hB : 0 ≤ B) (H : ℝ) {c : ℕ → ℝ} (hc : c ∈ CodeCube) (r : ℝ) :
    let s := fun i => f_min (1/25) B H c (source r i)
    let I := Finset.range 19
    (∑ i ∈ I, weight r i * (1/25 * (s i - source r i)^2)) +
      (∫ y, fourDensity I (weight r) s 18 y) ≤
      ∑ i ∈ I, weight r i * m_c (1/25) B H c (source r i) := by
  intro s I
  have hk : 0 < (1:ℝ)/25 := by norm_num
  have hm : Monotone s := by
    apply (f_min_mono hk hB H hc).comp
    intro i j hij
    unfold source
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hI : I.Nonempty := ⟨0,by simp [I]⟩
  have h := (integrated I (weight r) s 18 (g_c B H c) hI
    (fun i _ => exp_pos _) hm (fun i _ => riskInt hB hc (s i))).2
  refine (add_le_add le_rfl h).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Q_c_f_min_eq_m_c hk hB H hc, ← mul_add]
  rfl

end ChainCertificate
end Witsenhausen

