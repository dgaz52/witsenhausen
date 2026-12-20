module
public import Witsenhausen.CorrectionSplit

@[expose] public section

/-!
# Lower cells for the mixed correction

Each cell is placed about the true link midpoint. Its nominal distances
use the rounded gap. The half-cell and half-gap uncertainties together
cost one mesh width for the central masses. One more mesh width covers
rounding of the outer gaps.
-/

open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate
noncomputable section

def normalMass (w x : ℝ) := w * gaussianPDFReal 0 1 x

private theorem mass_decreasing {w x y : ℝ} (hw : 0 ≤ w) (hx : |x| ≤ |y|) :
    normalMass w y ≤ normalMass w x := by
  unfold normalMass
  apply mul_le_mul_of_nonneg_left _ hw
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2,sq_abs x,sq_abs y]

private theorem positive_mass {w : ℝ} (hw : 0 < w) (x : ℝ) :
    0 < normalMass w x := mul_pos hw (gaussianPDFReal_pos _ _ _ one_ne_zero)

def mixedCell (a b u v x P Q m : ℝ) :=
  let l := x/2+m
  let r := x/2-m
  let U := normalMass u (l+P+2/80)
  let R := normalMass v (r+Q+2/80)
  mixedNumerator (normalMass a (l+1/80)) (normalMass b (r+1/80)) U R /
  mixedDenominator (normalMass a (l-1/80)) (normalMass b (r-1/80)) U R *
    (x-1/80)^2

theorem mixedCell_nonneg {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hv : 0 < v) (x P Q m : ℝ) : 0 ≤ mixedCell a b u v x P Q m := by
  have := positive_mass ha (x/2+m+1/80)
  have := positive_mass hb (x/2-m+1/80)
  have := positive_mass ha (x/2+m-1/80)
  have := positive_mass hb (x/2-m-1/80)
  have := positive_mass hu (x/2+m+P+2/80)
  have := positive_mass hv (x/2-m+Q+2/80)
  dsimp only [mixedCell,mixedNumerator,mixedDenominator]
  positivity

theorem mixedCell_le {a b u v x P Q m y t g f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hx : 4 ≤ x)
    (ht : |x-t| ≤ 1/80) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hP : g ≤ P+1/80) (hQ : f ≤ Q+1/80) (hm : |m| ≤ 3/2)
    (hy : |y-m| ≤ 1/160) :
    mixedCell a b u v x P Q m ≤
      mixed (normalMass a (y+t/2)) (normalMass b (y-t/2))
        (normalMass u (y+t/2+g)) (normalMass v (y-t/2-f)) * t^2 := by
  rw [abs_le] at ht hm hy
  have h1 : |x/2+m-1/80| ≤ |y+t/2| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ x/2+m-1/80)]
    exact le_trans (by linarith : x/2+m-1/80 ≤ y+t/2) (le_abs_self _)
  have h2 : |x/2-m-1/80| ≤ |y-t/2| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ x/2-m-1/80)]
    exact le_trans (by linarith : x/2-m-1/80 ≤ -(y-t/2)) (neg_le_abs _)
  have h3 : |y+t/2| ≤ |x/2+m+1/80| := by
    apply le_trans _ (le_abs_self _)
    rw [abs_le]; constructor <;> linarith
  have h4 : |y-t/2| ≤ |x/2-m+1/80| := by
    apply le_trans _ (le_abs_self _)
    rw [abs_le]; constructor <;> linarith
  have h5 : |y+t/2+g| ≤ |x/2+m+P+2/80| := by
    apply le_trans _ (le_abs_self _)
    rw [abs_le]; constructor <;> linarith
  have h6 : |y-t/2-f| ≤ |x/2-m+Q+2/80| := by
    apply le_trans _ (le_abs_self _)
    rw [abs_le]; constructor <;> linarith
  apply mul_le_mul _ (pow_le_pow_left₀ (by linarith : 0 ≤ x-1/80) (by linarith : x-1/80 ≤ t) 2)
    (sq_nonneg _) (mixed_nonneg (positive_mass ha _).le (positive_mass hb _).le
      (positive_mass hu _).le (positive_mass hv _).le)
  exact mixed_interval (positive_mass ha _) (positive_mass hb _)
    (positive_mass ha _).le (positive_mass hb _).le (positive_mass hu _).le (positive_mass hv _).le
    (mass_decreasing ha.le h3) (mass_decreasing hb.le h4) (mass_decreasing hu.le h5)
    (mass_decreasing hv.le h6) (mass_decreasing ha.le h1) (mass_decreasing hb.le h2)

def mixedSum (a b u v x P Q : ℝ) :=
  ∑ j ∈ Finset.range 240, (1/80)*mixedCell a b u v x P Q (-3/2+j/80+1/160)

/-- Integration over the 240 cells requires only local pointwise lower bounds. -/
theorem sum_cells {G : ℝ → ℝ} (hi : Integrable G) (hn : ∀ y, 0 ≤ G y)
    (c : ℝ) (f : ℝ → ℝ)
    (h : ∀ m, |m| ≤ 3/2 → ∀ y, |y-m| ≤ 1/160 → f m ≤ G (c+y)) :
    (∑ j ∈ Finset.range 240, (1/80)*f (-3/2+j/80+1/160)) ≤ ∫ y, G y := by
  have hb (n : ℕ) (hN : n ≤ 240) :
      (∑ j ∈ Finset.range n, (1/80)*f (-3/2+j/80+1/160)) ≤
      ∫ y in c-3/2..c-3/2+n/80, G y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm : (n:ℝ) ≤ 239 := by exact_mod_cast (show n ≤ 239 by omega)
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
      let l := c-3/2+n/80
      let r := c-3/2+(↑(n+1):ℝ)/80
      let m := -3/2+(n:ℝ)/80+1/160
      have hm' : |m| ≤ 3/2 := by unfold m; rw [abs_le]; constructor <;> linarith
      have he : r-l = 1/80 := by unfold r l; push_cast; ring
      have hh : (1/80)*f m ≤ ∫ y in l..r, G y := by
        rw [← he,← smul_eq_mul,← intervalIntegral.integral_const]
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          hi.intervalIntegrable
        intro y hy
        have hz : |y-c-m| ≤ 1/160 := by
          obtain ⟨h1,h2⟩ := hy
          unfold r at h2
          push_cast at h2
          unfold l at h1
          unfold m
          rw [abs_le]; constructor <;> linarith
        simpa only [add_sub_cancel] using h m hm' (y-c) hz
      rw [Finset.sum_range_succ]
      exact (add_le_add (ih (by omega)) hh).trans_eq
        (intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable)
  have hh := hb 240 le_rfl
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity))] at hh
  exact hh.trans (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))

end
end Witsenhausen.ChainCertificate
