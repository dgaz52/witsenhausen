module
public import Witsenhausen.LowerCertificate

@[expose] public section

/-!
# Common random shift for an ordered chain

A single uniform shift rounds every displacement. Subtraction cancels
that shift in the gap error, so gaps and displacements both have error
strictly below one mesh width. The lattice constraint and zero bias
then give the same quarter-square bound on both variances.
-/

open MeasureTheory Filter Set
namespace Witsenhausen.ChainCertificate
noncomputable section

def phase : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure phase := by
  constructor
  simp [phase]

def rounded (h u z : ℝ) := h * (⌊u/h + z⌋ : ℝ)

def roundedGap (h : ℝ) (n : ℕ) (u v z : ℝ) :=
  (n:ℝ)*h + rounded h v z - rounded h u z

structure MeshLaw (h x : ℝ) (Y : ℝ → ℝ) : Prop where
  integrable : Integrable Y phase
  mean : (∫ z, Y z ∂phase) = x
  lattice : ∀ z, ∃ i : ℤ, Y z = h * (i:ℝ)
  error : ∀ z ∈ Ico (0:ℝ) 1, |Y z - x| < h

private theorem shifted_error {h : ℝ} (hh : 0 < h) (u z : ℝ) :
    h*(z-1) < rounded h u z - u ∧ rounded h u z - u ≤ h*z := by
  have e := mul_div_cancel₀ u hh.ne'
  unfold rounded
  constructor
  · linarith [mul_lt_mul_of_pos_left (Int.lt_floor_add_one (u/h+z)) hh]
  · linarith [mul_le_mul_of_nonneg_left (Int.floor_le (u/h+z)) hh.le]

private theorem phase_mem : ∀ᵐ z ∂phase, z ∈ Ico (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

theorem rounded_law {h : ℝ} (hh : 0 < h) (u : ℝ) :
    MeshLaw h u (rounded h u) := by
  let m := ⌊u/h⌋
  let t := (m:ℝ)+1-u/h
  have h1 : (m:ℝ) ≤ u/h := Int.floor_le _
  have h2 : u/h < (m:ℝ)+1 := Int.lt_floor_add_one _
  have ht : 0 < t := sub_pos.mpr h2
  have ht' : t ≤ 1 := by unfold t; linarith
  let g := (Ico t 1).indicator (fun _ => h)
  have hg : Integrable g phase := (integrable_const _).indicator measurableSet_Ico
  have eq : rounded h u =ᵐ[phase] (fun z => h*(m:ℝ) + g z) := by
    filter_upwards [phase_mem] with z hz
    obtain ⟨hz,hz'⟩ := hz
    unfold rounded g
    by_cases htz : t ≤ z
    · have he : ⌊u/h+z⌋ = m+1 := by
        rw [Int.floor_eq_iff]
        push_cast
        unfold t at htz
        constructor <;> linarith
      rw [indicator_of_mem (show z ∈ Ico t 1 from ⟨htz,hz'⟩), he]
      push_cast
      ring
    · have he : ⌊u/h+z⌋ = m := by
        rw [Int.floor_eq_iff]
        unfold t at htz
        constructor <;> linarith
      rw [indicator_of_notMem (show z ∉ Ico t 1 from fun hz => htz hz.1), he, add_zero]
  refine ⟨((integrable_const _).add hg).congr eq.symm, ?_, fun z => ⟨_,rfl⟩, ?_⟩
  · rw [integral_congr_ae eq, integral_add (integrable_const _) hg, integral_const,
      probReal_univ,one_smul]
    have he : (∫ z, g z ∂phase) = (1-t)*h := by
      unfold g phase
      rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr (Ico_subset_Ico ht.le le_rfl), setIntegral_const,smul_eq_mul,
        Real.volume_real_Ico_of_le ht']
    rw [he]
    unfold t
    field_simp
    ring
  · intro z hz
    obtain ⟨hz,hz'⟩ := hz
    obtain ⟨hl,hu⟩ := shifted_error hh u z
    rw [abs_lt]
    constructor <;> nlinarith

theorem gap_law {h : ℝ} (hh : 0 < h) (n : ℕ) (u v : ℝ) :
    MeshLaw h ((n:ℝ)*h + v - u) (roundedGap h n u v) := by
  have hu := rounded_law hh u
  have hv := rounded_law hh v
  have hi : Integrable (fun z => (n:ℝ)*h + rounded h v z) phase :=
    (integrable_const _).add hv.integrable
  refine ⟨hi.sub hu.integrable,?_,?_,?_⟩
  · unfold roundedGap
    rw [integral_sub hi hu.integrable,integral_add (integrable_const _) hv.integrable,
      integral_const,probReal_univ,one_smul,hu.mean,hv.mean]
  · intro z
    obtain ⟨i,hi⟩ := hu.lattice z
    obtain ⟨j,hj⟩ := hv.lattice z
    refine ⟨n+j-i,?_⟩
    unfold roundedGap
    rw [hi,hj]
    push_cast
    ring
  · intro z _
    obtain ⟨a,b⟩ := shifted_error hh u z
    obtain ⟨c,d⟩ := shifted_error hh v z
    unfold roundedGap
    rw [abs_lt]
    constructor <;> linarith

theorem gap_nonneg {h : ℝ} (hh : 0 < h) {n : ℕ} {u v : ℝ}
    (ho : 0 ≤ (n:ℝ)*h + v - u) (z : ℝ) : 0 ≤ roundedGap h n u v z := by
  have hl : u/h + z ≤ v/h + z + (n:ℝ) := by field_simp; linarith
  have hf := Int.floor_mono hl
  rw [Int.floor_add_natCast] at hf
  have hf' : (⌊u/h + z⌋:ℝ) ≤ (⌊v/h + z⌋:ℝ) + n := by exact_mod_cast hf
  unfold roundedGap rounded
  linarith [mul_le_mul_of_nonneg_left hf' hh.le]

namespace MeshLaw
variable {h x : ℝ} {Y : ℝ → ℝ}

theorem neighbors (hY : MeshLaw h x Y) (hh : 0 < h) (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) :
    Y z = h * (⌊x/h⌋:ℝ) ∨ Y z = h * (⌊x/h⌋:ℝ) + h := by
  obtain ⟨i,hi⟩ := hY.lattice z
  have hb := hY.error z hz
  rw [hi, abs_lt] at hb
  have he := mul_div_cancel₀ x hh.ne'
  have hl : ⌊x/h⌋ < i+1 := by
    have : (⌊x/h⌋:ℝ) < i+1 := by
      apply lt_of_mul_lt_mul_left _ hh.le
      linarith [mul_le_mul_of_nonneg_left (Int.floor_le (x/h)) hh.le]
    exact_mod_cast this
  have hu : i < ⌊x/h⌋+2 := by
    have : (i:ℝ) < (⌊x/h⌋:ℝ)+2 := by
      apply lt_of_mul_lt_mul_left _ hh.le
      linarith [mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x/h)) hh]
    exact_mod_cast this
  rcases show i = ⌊x/h⌋ ∨ i = ⌊x/h⌋+1 by omega with hi'|hi'
  · left; rw [hi,hi']
  · right; rw [hi,hi']; push_cast; ring

theorem integrable_comp (hY : MeshLaw h x Y) (hh : 0 < h) (F : ℝ → ℝ) :
    Integrable (fun z => F (Y z)) phase := by
  let l := h * (⌊x/h⌋:ℝ)
  let r := (F (l+h)-F l)/h
  refine ((integrable_const (F l)).add
    ((hY.integrable.sub (integrable_const l)).const_mul r)).congr ?_
  filter_upwards [phase_mem] with z hz
  change F l + r*(Y z-l) = F (Y z)
  have hn : Y z = l ∨ Y z = l+h := hY.neighbors hh z hz
  rcases hn with he|he
  · rw [he]; ring
  · rw [he]
    unfold r
    field_simp
    ring

theorem variance (hY : MeshLaw h x Y) (hh : 0 < h) :
    (∫ z, (Y z - x)^2 ∂phase) ≤ h^2/4 := by
  let r := x - h * (⌊x/h⌋:ℝ)
  have he : (fun z => (Y z-x)^2) =ᵐ[phase]
      (fun z => (h-2*r)*(Y z-x) + r*(h-r)) := by
    filter_upwards [phase_mem] with z hz
    unfold r
    rcases hY.neighbors hh z hz with e|e <;> rw [e] <;> ring
  have hi : Integrable (fun z => Y z-x) phase := hY.integrable.sub (integrable_const x)
  rw [integral_congr_ae he,integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_sub hY.integrable (integrable_const _),hY.mean,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  nlinarith [sq_nonneg (h-2*r)]

/-- A pointwise quadratic upper estimate is needed only at the two
neighboring mesh values. The linear term cancels by unbiasedness. -/
theorem expected_cost (hY : MeshLaw h x Y) (hh : 0 < h)
    (F : ℝ → ℝ) (d C : ℝ) (hc : 0 ≤ C)
    (hF : ∀ y, |y-x| < h → F y ≤ F x + d*(y-x) + C*(y-x)^2) :
    (∫ z, F (Y z) ∂phase) ≤ F x + C*h^2/4 := by
  have hi : Integrable (fun z => Y z-x) phase := hY.integrable.sub (integrable_const x)
  have h1 : Integrable (fun z => F x + d*(Y z-x)) phase :=
    (integrable_const _).add (hi.const_mul _)
  have h2 : Integrable (fun z => (Y z-x)^2) phase := hY.integrable_comp hh (fun y => (y-x)^2)
  have h : (∫ z, F (Y z) ∂phase) ≤ ∫ z, F x+d*(Y z-x)+C*(Y z-x)^2 ∂phase :=
    integral_mono_ae (hY.integrable_comp hh F) (h1.add (h2.const_mul C))
      (phase_mem.mono fun z hz => hF (Y z) (hY.error z hz))
  rw [integral_add h1 (h2.const_mul C),integral_add (integrable_const _) (hi.const_mul d),
    integral_const_mul,integral_const_mul,integral_sub hY.integrable (integrable_const _),
    hY.mean,integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
  linarith [mul_le_mul_of_nonneg_left (hY.variance hh) hc]

end MeshLaw

theorem effort_rounding {h : ℝ} (hh : 0 < h) (u : ℝ) :
    (∫ z, (rounded h u z)^2/25 ∂phase) ≤ u^2/25 + h^2/100 := by
  have he := (rounded_law hh u).expected_cost hh (fun y => y^2/25) (2*u/25)
    (1/25) (by norm_num) (by intro y _; exact le_of_eq (by ring))
  linarith

theorem binary_rounding {h : ℝ} (hh : 0 < h) (n : ℕ) (u v : ℝ)
    (F : ℝ → ℝ) (d C : ℝ) (hc : 0 ≤ C)
    (hF : ∀ y, |y-(n*h+v-u)| < h →
      F y ≤ F (n*h+v-u) + d*(y-(n*h+v-u)) + C/2*(y-(n*h+v-u))^2) :
    (∫ z, F (roundedGap h n u v z) ∂phase) ≤ F (n*h+v-u)+C*h^2/8 := by
  have he := (gap_law hh n u v).expected_cost hh F d (C/2) (by positivity) hF
  linarith

/-- Indices from −360 to 360 are stored in slots 0 through 720.
The remaining slot, 721, records overflow in either direction. -/
def encodeIndex (i : ℤ) : Fin 722 :=
  if h : -360 ≤ i ∧ i ≤ 360 then ⟨(i+360).toNat, by omega⟩ else 721

def chainSymbols (h : ℝ) (u : ℕ → ℝ) (z : ℝ) (j : ℕ) : Fin 722 :=
  encodeIndex ⌊u j/h + z⌋

def symbolEffort (h : ℝ) (a : Fin 722) : ℝ :=
  if a = 721 then (360*h)^2/25 else (h*((a.val:ℝ)-360))^2/25

theorem encode_regular (i : ℤ) (hi : encodeIndex i ≠ 721) :
    ((encodeIndex i).val:ℤ) = i+360 := by
  unfold encodeIndex at *
  split at hi <;> simp_all; omega

theorem encoded_effort (h : ℝ) (i : ℤ) :
    symbolEffort h (encodeIndex i) = min ((h*(i:ℝ))^2/25) ((360*h)^2/25) := by
  by_cases hi : -360 ≤ i ∧ i ≤ 360
  · have he : encodeIndex i ≠ 721 := by
      unfold encodeIndex
      rw [dite_eq_left hi]
      intro he
      have hval := congrArg Fin.val he
      change (i+360).toNat = 721 at hval
      omega
    have hx : ((encodeIndex i).val:ℝ) = i+360 := by exact_mod_cast encode_regular i he
    have hl : (-360:ℝ) ≤ i := by exact_mod_cast hi.1
    have hu : (i:ℝ) ≤ 360 := by exact_mod_cast hi.2
    rw [symbolEffort,ite_eq_right he,hx,add_sub_cancel_right,min_eq_left]
    rw [mul_pow,mul_pow,mul_comm ((360:ℝ)^2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
      (by norm_num)
  · have he : encodeIndex i = 721 := dite_eq_right hi
    rw [he,symbolEffort,ite_eq_left rfl,min_eq_right]
    have hl : (i:ℝ) < -360 ∨ 360 < (i:ℝ) := by
      exact_mod_cast (show i < -360 ∨ 360 < i by omega)
    rw [mul_pow,mul_pow,mul_comm ((360:ℝ)^2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by rcases hl with h|h <;> nlinarith) (sq_nonneg _))
      (by norm_num)

theorem overflow_effort {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) (j : ℕ) :
    (∫ z, symbolEffort h (chainSymbols h u z j) ∂phase) ≤ (u j)^2/25 + h^2/100 := by
  simp only [chainSymbols,encoded_effort]
  refine le_trans ?_ (effort_rounding hh (u j))
  exact integral_mono ((rounded_law hh (u j)).integrable_comp hh
    (fun y => min (y^2/25) ((360*h)^2/25)))
    ((rounded_law hh (u j)).integrable_comp hh (fun y => y^2/25))
    (fun z => min_le_left _ _)

theorem regular_gap (h : ℝ) (u : ℕ → ℝ) (z : ℝ) (j : ℕ)
    (ha : chainSymbols h u z j ≠ 721) (hb : chainSymbols h u z (j+1) ≠ 721) :
    roundedGap h 203 (u j) (u (j+1)) z =
      h * (203 + ((chainSymbols h u z (j+1)).val:ℝ) - (chainSymbols h u z j).val) := by
  have h1 : ((chainSymbols h u z j).val:ℝ) = (⌊u j/h+z⌋:ℝ)+360 := by
    exact_mod_cast encode_regular _ ha
  have h2 : ((chainSymbols h u z (j+1)).val:ℝ) = (⌊u (j+1)/h+z⌋:ℝ)+360 := by
    exact_mod_cast encode_regular _ hb
  rw [h1,h2]
  unfold roundedGap rounded
  push_cast
  ring

theorem symbols_feasible {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) (z : ℝ)
    (ho : ∀ j < 18, 0 ≤ 203*h + u (j+1) - u j) :
    let f := chainSymbols h u z
    ∀ j < 18, (0:ℤ) ≤ if f j = 721 ∨ f (j+1) = 721 then 721
      else 203 + ((f (j+1)).val:ℤ) - (f j).val := by
  intro f j hj
  split
  · decide
  next hne =>
    have hg := gap_nonneg hh (n := 203) (u := u j) (v := u (j+1))
      (by simpa using ho j hj) z
    rw [regular_gap h u z j (not_or.mp hne).1 (not_or.mp hne).2] at hg
    exact_mod_cast nonneg_of_mul_nonneg_right hg hh

end
end Witsenhausen.ChainCertificate
