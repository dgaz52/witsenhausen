module
public import Witsenhausen.TripleMidpoint

@[expose] public section

/-!
# Active windows for the triple correction

The two ranges of rounded gaps are separated by more than two mesh
widths. A fixed true gap therefore selects a single window for averaging.
A main gap above two receives the full cross term. Two smaller gaps
receive one half each.
-/

open MeasureTheory ProbabilityTheory Real Filter Set
namespace Witsenhausen.ChainCertificate
noncomputable section

def active (x z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 7/4 ∧ ((0 ≤ x ∧ x ≤ 7/4) ∨ (3 ≤ x ∧ x ≤ 9))

def largeSlope (x z : ℝ) := max (2*x+z) (21-2*x+z) + 0.06 + 2/(x-1/80)
def trueSlope (t g : ℝ) := if 2 ≤ t then max (2*t+g) (21-2*t+g)+2/t else 16
def tableSlope (x z : ℝ) := if 2 ≤ x then largeSlope x z else 16
def lo (x : ℝ) := if 2 ≤ x then (0:ℝ) else -4
def count (x : ℝ) := if 2 ≤ x then (140:ℕ) else 160
def hi (x : ℝ) := lo x + (count x:ℝ)/20
def squareFactor (x : ℝ) := if 2 ≤ x then x^2 else (max 0 (x-1/80))^2
def crossFactor (x z : ℝ) :=
  (if 2 ≤ x then (2:ℝ) else 1)*max 0 (x-1/80)*max 0 (z-1/80)
def crossShare (t g : ℝ) := if 2 ≤ g then (0:ℝ) else if 2 ≤ t then 2*g*t else g*t

theorem crossShare_nonneg {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) : 0 ≤ crossShare t g := by
  unfold crossShare
  split_ifs <;> positivity

theorem crossShare_le {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) :
    crossShare t g + crossShare g t ≤ 2*g*t := by
  unfold crossShare
  split_ifs <;> nlinarith [mul_nonneg hg ht]

theorem window_order (x : ℝ) : lo x ≤ hi x := le_add_of_nonneg_right (by positivity)

theorem window_spec {x z t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g)
    (ha : active x z) (hx : |x-t| < 1/80) (hz : |z-g| < 1/80) :
    (2 ≤ x ↔ 2 ≤ t) ∧ lo x = lo t ∧ hi x = hi t ∧
    trueSlope t g ≤ tableSlope x z ∧ trueSlope t g ≤ 21 ∧
    crossFactor x z ≤ crossShare t g ∧
    ∀ y ∈ Icc (lo t) (hi t), 2*|y-t| + |y+g| + (if 2 ≤ t then 2/t else 0) ≤ trueSlope t g := by
  obtain ⟨hz1,hz2,hx'⟩ := ha
  rw [abs_lt] at hx hz
  have hgt : ¬ 2 ≤ g := by linarith
  have hm : max 0 (x-1/80) ≤ t := max_le ht (by linarith)
  have hn : max 0 (z-1/80) ≤ g := max_le hg (by linarith)
  rcases hx' with h|h
  · have ht' : ¬ 2 ≤ t := by linarith
    have hx1 : ¬ 2 ≤ x := by linarith
    simp only [hx1,ht',lo,hi,count,trueSlope,tableSlope,crossShare,crossFactor,hgt,
      ite_false,one_mul,iff_self,true_and,le_refl,add_zero]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [mul_comm g]
      exact mul_le_mul hm hn (le_max_left _ _) ht
    · intro y hy
      obtain ⟨h1,h2⟩ := hy
      norm_num at h2
      rcases le_total 0 (y-t) with e|e <;> rcases le_total 0 (y+g) with f|f <;>
        first | (rw [abs_of_nonneg e,abs_of_nonneg f]; linarith)
              | (rw [abs_of_nonneg e,abs_of_nonpos f]; linarith)
              | (rw [abs_of_nonpos e,abs_of_nonneg f]; linarith)
              | (rw [abs_of_nonpos e,abs_of_nonpos f]; linarith)
  · have ht' : 2 ≤ t := by linarith
    have hx1 : 2 ≤ x := by linarith
    simp only [hx1,ht',lo,hi,count,trueSlope,tableSlope,crossShare,crossFactor,hgt,
      ite_false,ite_true,iff_self,true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold largeSlope
      apply add_le_add _ (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
      apply max_le
      · linarith [le_max_left (2*x+z) (21-2*x+z)]
      · linarith [le_max_right (2*x+z) (21-2*x+z)]
    · have h1 : 2/t ≤ 1 := (div_le_one_of_le₀ ht' (by linarith))
      rw [← max_add_add_right]
      apply max_le <;> linarith
    · rw [mul_right_comm (2:ℝ) g t]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hn (le_max_left _ _) (by positivity)
    · intro y hy
      obtain ⟨h1,h2⟩ := hy
      norm_num at h2
      apply add_le_add _ le_rfl
      rw [abs_of_nonneg (by linarith : 0 ≤ y+g)]
      rcases le_total 0 (y-t) with e|e
      · rw [abs_of_nonneg e]; linarith [le_max_right (2*t+g) (21-2*t+g)]
      · rw [abs_of_nonpos e]; linarith [le_max_left (2*t+g) (21-2*t+g)]

theorem square_average_large {u a b t g y B : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    {X Y F : ℝ → ℝ} (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y)
    (ht : 2 ≤ t) (he : 2*|y-t| + |y+g| + 2/t ≤ B) (hB : B ≤ 21)
    (hi : Integrable F phase)
    (hF : ∀ z ∈ Ico (0:ℝ) 1, 0 < F z →
      F z * tripleDivisor B ≤ (X z)^2 * squareTerm u a b y (X z) (Y z)) :
    (∫ z, F z ∂phase) ≤ t^2 * squareTerm u a b y t g := by
  have hm := gaussian_tilt hu ha hb y t g
  obtain ⟨_,_,he₁,he₂,hd,hd',_⟩ := hm t g
  have hc : 0 ≤ squareTerm u a b y t g := by
    have := gaussianPDFReal_nonneg 0 1 (y+g)
    have := gaussianPDFReal_nonneg 0 1 y
    have := gaussianPDFReal_nonneg 0 1 (y-t)
    dsimp only [squareTerm,crossTerm,coeff]
    positivity
  have ht' : 0 < t := by linarith
  have haux {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) (he₁ : 0 ≤ e) (he₂ : e ≤ 1) :
      |d*(y-t)+2/t| + |-e*(y+g)| ≤ B := by
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hd,abs_of_nonneg he₁,abs_of_pos (by positivity : 0 < 2/t)]
    linarith [mul_le_mul_of_nonneg_right hd' (abs_nonneg (y-t)),
      mul_le_mul_of_nonneg_right he₂ (abs_nonneg (y+g))]
  apply triple_average hX hY (mul_nonneg (sq_nonneg t) hc) (haux hd hd' he₁ he₂) hB hi
  intro z hz hp
  have hx := abs_lt.mp (hX.error z hz)
  have h0 : 0 ≤ X z := by linarith
  have hn : 0 ≤ squareTerm u a b y (X z) (Y z) := by
    have := gaussianPDFReal_nonneg 0 1 (y+Y z)
    have := gaussianPDFReal_nonneg 0 1 y
    have := gaussianPDFReal_nonneg 0 1 (y-X z)
    dsimp only [squareTerm,crossTerm,coeff]
    positivity
  have hx1 : X z ≤ t * exp ((X z-t)/t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) ht'.le)
    field_simp
    linarith
  refine (hF z hz hp).trans ((mul_le_mul (pow_le_pow_left₀ h0 hx1 2)
    (hm (X z) (Y z)).2.2.2.2.2.2.2 hn (sq_nonneg _)).trans ?_)
  rw [mul_pow,mul_mul_mul_comm,sq (exp _),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hc)
  rw [exp_le_exp]
  apply le_trans _ (le_add_of_nonneg_right (sq_nonneg _))
  exact le_of_eq (by ring)

end
end Witsenhausen.ChainCertificate
