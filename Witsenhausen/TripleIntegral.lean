module
public import Witsenhausen.TripleWindows

@[expose] public section

/-!
# Integration of one oriented triple

Each gap has two possible neighboring lattice values. Consequently an
arbitrary function of the pair can be integrated over the phase, and
integrable functions of the observation at the four possible outcomes
can be averaged before or after integrating over the observation.
-/

open MeasureTheory ProbabilityTheory Real Filter Set
namespace Witsenhausen.ChainCertificate
noncomputable section

private theorem mix_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {t : ℝ} {X : ℝ → ℝ} (hX : MeshLaw (1/80) t X) {p : Ω → ℝ}
    (hp : QuasiMeasurePreserving p μ phase) (hpm : Measurable p)
    (f : ℝ → Ω → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    Integrable (fun z => f (X (p z)) z) μ := by
  let l := (1/80:ℝ) * (⌊t/(1/80)⌋:ℝ)
  let g := hX.integrable.aemeasurable.mk X
  let S := {z | g (p z) = l}
  have hs : MeasurableSet S :=
    measurableSet_eq_fun (hX.integrable.aemeasurable.measurable_mk.comp hpm) measurable_const
  refine (((hf l).indicator hs).add ((hf (l+1/80)).indicator hs.compl)).congr ?_
  have hz : ∀ᵐ z ∂phase, z ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [hp.ae hz,hp.ae hX.integrable.aemeasurable.ae_eq_mk] with z hz he
  have hn : X (p z) = l ∨ X (p z) = l+1/80 := hX.neighbors (by norm_num) _ hz
  have eq : X (p z) = g (p z) := he
  rcases hn with h|h
  · have h1 : z ∈ S := eq.symm.trans h
    simp [h1,h]
  · have h1 : z ∉ S := by change ¬g (p z) = l; linarith
    simp [h1,h]

theorem mesh_pair_integrable {t g : ℝ} {X Y : ℝ → ℝ}
    (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y) (F : ℝ → ℝ → ℝ) :
    Integrable (fun z => F (X z) (Y z)) phase :=
  mix_integrable hX (QuasiMeasurePreserving.id phase) measurable_id
    (fun x z => F x (Y z)) (fun x => hY.integrable_comp (by norm_num) _)

private theorem mesh_swap {t g : ℝ} {X Y : ℝ → ℝ}
    (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y) (F : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ x z, Integrable (F x z)) :
    Integrable (fun y => ∫ z, F (X z) (Y z) y ∂phase) ∧
    (∫ z, (∫ y, F (X z) (Y z) y) ∂phase) =
      ∫ y, ∫ z, F (X z) (Y z) y ∂phase := by
  have hi : Integrable (fun p : ℝ × ℝ => F (X p.1) (Y p.1) p.2) (phase.prod volume) := by
    refine mix_integrable hX Measure.quasiMeasurePreserving_fst measurable_fst
      (fun x p => F x (Y p.1) p.2) ?_
    intro x
    exact mix_integrable hY Measure.quasiMeasurePreserving_fst measurable_fst (fun z p => F x z p.2)
      (fun z => (hf x z).comp_snd phase)
  exact ⟨hi.integral_prod_right,integral_integral_swap (f := fun z y => F (X z) (Y z) y) hi⟩

def trueTriple (u a b t g y : ℝ) :=
  t^2 * squareTerm u a b y t g + crossShare t g * crossTerm u a b y t g

theorem term_positive {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (y t g : ℝ) : 0 ≤ crossTerm u a b y t g ∧ 0 ≤ squareTerm u a b y t g := by
  have := gaussianPDFReal_nonneg 0 1 (y+g)
  have := gaussianPDFReal_nonneg 0 1 y
  have := gaussianPDFReal_nonneg 0 1 (y-t)
  dsimp only [squareTerm,crossTerm,coeff]
  constructor <;> positivity

theorem trueTriple_nonneg {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (y : ℝ) : 0 ≤ trueTriple u a b t g y :=
  add_nonneg (mul_nonneg (sq_nonneg _) (term_positive hu ha hb y t g).2)
    (mul_nonneg (crossShare_nonneg ht hg) (term_positive hu ha hb y t g).1)

theorem trueTriple_int {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) : Integrable (trueTriple u a b t g) := by
  obtain ⟨h1,h2⟩ := triple_continuous hu ha hb t g
  have h : Continuous (trueTriple u a b t g) :=
    (continuous_const.mul h2).add (continuous_const.mul h1)
  refine ((((integrable_gaussianPDFReal 0 1).comp_add_left g).const_mul u).const_mul
    (t^2+crossShare t g)).mono' h.aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_of_nonneg (trueTriple_nonneg hu ha hb ht hg y)]
  let U := u*gaussianPDFReal 0 1 (y+g)
  let A := a*gaussianPDFReal 0 1 y
  let B := b*gaussianPDFReal 0 1 (y-t)
  have hU : 0 ≤ U := mul_nonneg hu (gaussianPDFReal_nonneg _ _ _)
  have hA : 0 < A := mul_pos ha (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hB : 0 < B := mul_pos hb (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hc : crossTerm u a b y t g ≤ U := by
    change U*B/(U+A+B) ≤ U
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hU
  have hd : squareTerm u a b y t g ≤ U :=
    (mul_le_of_le_one_right (term_positive hu ha hb y t g).1
      (show B/(A+B) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity))).trans hc
  change trueTriple u a b t g y ≤ (t^2+crossShare t g)*(u*gaussianPDFReal 0 1 (g+y))
  rw [add_comm g y,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hc (crossShare_nonneg ht hg))

open Classical in
def corrected (u a b x z y : ℝ) :=
  if active x z then
    (squareFactor x * squareTerm u a b y x z + crossFactor x z * crossTerm u a b y x z) /
      tripleDivisor (tableSlope x z)
  else 0

open Classical in
def tripleEntry (u a b x z : ℝ) :=
  if active x z then
    (squareFactor x * tripleSum (fun y => squareTerm u a b y x z) (tripleCurvature x z) (lo x) (count x)
      + crossFactor x z * tripleSum (fun y => crossTerm u a b y x z) (tripleCurvature x z) (lo x) (count x)) /
      tripleDivisor (tableSlope x z)
  else 0

theorem corrected_continuous {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (x z : ℝ) : Continuous (corrected u a b x z) := by
  obtain ⟨hc,hd⟩ := triple_continuous hu ha hb x z
  unfold corrected
  by_cases h : active x z
  · simp only [h,ite_true]
    exact ((continuous_const.mul hd).add (continuous_const.mul hc)).div_const _
  · simp only [h,ite_false]
    exact continuous_const

theorem factors_nonnegative (x z B : ℝ) :
    0 ≤ squareFactor x ∧ 0 ≤ crossFactor x z ∧ 0 < tripleDivisor B := by
  unfold squareFactor crossFactor tripleDivisor
  split <;> exact ⟨by positivity,by positivity,by positivity⟩

theorem corrected_nonnegative {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (x z y : ℝ) : 0 ≤ corrected u a b x z y := by
  obtain ⟨hc,hd⟩ := term_positive hu ha hb y x z
  obtain ⟨hs,hr,hb'⟩ := factors_nonnegative x z (tableSlope x z)
  unfold corrected
  split <;> positivity

open Classical in
theorem corrected_average {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) {X Y : ℝ → ℝ}
    (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y) (y : ℝ)
    (hy : y ∈ Icc (lo t) (hi t)) :
    (∫ z, corrected u a b (X z) (Y z) y ∂phase) ≤ trueTriple u a b t g y := by
  let B := trueSlope t g
  let S := fun x z => if active x z then
    squareFactor x * squareTerm u a b y x z / tripleDivisor (tableSlope x z) else 0
  let C := fun x z => if active x z then
    crossFactor x z * crossTerm u a b y x z / tripleDivisor (tableSlope x z) else 0
  have hw (z) (hz : z ∈ Ico (0:ℝ) 1) (h : active (X z) (Y z)) :=
    window_spec ht hg h (hX.error z hz) (hY.error z hz)
  by_cases hact : ∃ z ∈ Ico (0:ℝ) 1, active (X z) (Y z)
  · obtain ⟨z,hz,h⟩ := hact
    obtain ⟨_,_,_,_,hB,_,hE⟩ := hw z hz h
    have hy' := hE y hy
    have he : 2*|y-t|+|y+g| ≤ B := by
      unfold B
      exact le_trans (le_add_of_nonneg_right (by split <;> positivity)) hy'
    have hd (z) (hz : z ∈ Ico (0:ℝ) 1) (h : active (X z) (Y z)) :
        tripleDivisor B ≤ tripleDivisor (tableSlope (X z) (Y z)) := by
      have h0 : 0 ≤ B := le_trans (by positivity) he
      have hb' : B ≤ tableSlope (X z) (Y z) := (hw z hz h).2.2.2.1
      unfold tripleDivisor
      gcongr
    have hC : (∫ z, C (X z) (Y z) ∂phase) ≤
        crossShare t g * crossTerm u a b y t g := by
      apply cross_average hu ha hb hX hY (crossShare_nonneg ht hg) he hB
        (mesh_pair_integrable hX hY C)
      intro z hz hc
      unfold C at hc ⊢
      split at hc
      next h =>
        rw [ite_eq_left h]
        apply (mul_le_mul_of_nonneg_left (hd z hz h) hc.le).trans
        rw [div_mul_cancel₀ _ (factors_nonnegative 0 0 _).2.2.ne']
        exact mul_le_mul_of_nonneg_right (hw z hz h).2.2.2.2.2.1 (term_positive hu ha hb _ _ _).1
      next => exact (lt_irrefl _ hc).elim
    have hS (z) (hz : z ∈ Ico (0:ℝ) 1) (hc : 0 < S (X z) (Y z)) :
        S (X z) (Y z)*tripleDivisor B ≤
          (if 2 ≤ t then (X z)^2 else t^2)*squareTerm u a b y (X z) (Y z) := by
      unfold S at hc ⊢
      split at hc
      next h =>
        rw [ite_eq_left h]
        apply (mul_le_mul_of_nonneg_left (hd z hz h) hc.le).trans
        rw [div_mul_cancel₀ _ (factors_nonnegative 0 0 _).2.2.ne']
        apply mul_le_mul_of_nonneg_right _ (term_positive hu ha hb _ _ _).2
        unfold squareFactor
        simp only [(hw z hz h).1]
        split
        · exact le_rfl
        · have he := abs_lt.mp (hX.error z hz)
          exact pow_le_pow_left₀ (le_max_left _ _) (max_le ht (by linarith)) _
      next => exact (lt_irrefl _ hc).elim
    have hS' : (∫ z, S (X z) (Y z) ∂phase) ≤ t^2*squareTerm u a b y t g := by
      by_cases h : 2 ≤ t
      · simp only [h,ite_true] at hy' hS
        exact square_average_large hu ha hb hX hY h hy' hB (mesh_pair_integrable hX hY S) hS
      · simp only [h,ite_false] at hS
        exact square_average hu ha hb hX hY (sq_nonneg _) he hB (mesh_pair_integrable hX hY S) hS
    have eq (x z : ℝ) : corrected u a b x z y = S x z + C x z := by
      unfold corrected S C
      split <;> simp [add_div]
    simp_rw [eq]
    rw [integral_add (mesh_pair_integrable hX hY S) (mesh_pair_integrable hX hY C)]
    exact add_le_add hS' hC
  · apply le_trans _ (trueTriple_nonneg hu ha hb ht hg y)
    apply integral_nonpos_of_ae
    filter_upwards [show ∀ᵐ z ∂phase, z ∈ Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico]
      with z hz
    unfold corrected
    rw [ite_eq_right (show ¬active (X z) (Y z) from fun h => hact ⟨z,hz,h⟩)]
    exact le_rfl

theorem entry_integral {u a b t g x z : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hx : |x-t| < 1/80) (hz : |z-g| < 1/80) :
    max 0 (tripleEntry u a b x z) ≤ ∫ y in Ioc (lo t) (hi t), corrected u a b x z y := by
  apply max_le (integral_nonneg (corrected_nonnegative hu ha hb _ _))
  unfold tripleEntry
  split
  next h =>
    obtain ⟨_,hl,hr,_⟩ := window_spec ht hg h hx hz
    have hx' : 0 ≤ x := h.2.2.elim (fun e => e.1) (fun e => by linarith)
    obtain ⟨hc,hd⟩ := triple_quadrature hu ha hb hx' h.1 (lo x) (count x)
    obtain ⟨hs,hr',hD⟩ := factors_nonnegative x z (tableSlope x z)
    obtain ⟨h1,h2⟩ := triple_continuous hu ha hb x z
    rw [← hl,← hr,← intervalIntegral.integral_of_le (window_order _)]
    simp only [corrected,h,ite_true]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      ((show Continuous (fun y => squareFactor x * squareTerm u a b y x z) from
        continuous_const.mul h2).intervalIntegrable _ _)
      ((show Continuous (fun y => crossFactor x z * crossTerm u a b y x z) from
        continuous_const.mul h1).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hd hs) (mul_le_mul_of_nonneg_left hc hr')) hD.le
  next => exact integral_nonneg (corrected_nonnegative hu ha hb _ _)

theorem tripleEntry_average {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) {X Y : ℝ → ℝ}
    (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y) :
    (∫ z, max 0 (tripleEntry u a b (X z) (Y z)) ∂phase) ≤ ∫ y, trueTriple u a b t g y := by
  let I := Ioc (lo t) (hi t)
  let F := fun x z => I.indicator (corrected u a b x z)
  have hf (x z) : Integrable (F x z) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (corrected_continuous hu ha hb x z).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨hi,he⟩ := mesh_swap hX hY F hf
  apply le_trans _ (show (∫ z, (∫ y, F (X z) (Y z) y) ∂phase) ≤ ∫ y, trueTriple u a b t g y from ?_)
  · apply integral_mono_ae (mesh_pair_integrable hX hY (fun x z => max 0 (tripleEntry u a b x z)))
      (mesh_pair_integrable hX hY (fun x z => ∫ y, F x z y))
    filter_upwards [show ∀ᵐ z ∂phase, z ∈ Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico]
      with z hz
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioc]
    exact entry_integral hu ha hb ht hg (hX.error z hz) (hY.error z hz)
  · rw [he]
    apply integral_mono hi (trueTriple_int hu ha hb ht hg)
    intro y
    by_cases hy : y ∈ I
    · simp only [F,indicator_of_mem hy]
      exact corrected_average hu ha hb ht hg hX hY y (Ioc_subset_Icc_self hy)
    · simp only [F,indicator_of_notMem hy,integral_zero]
      exact trueTriple_nonneg hu ha hb ht hg y

end
end Witsenhausen.ChainCertificate
