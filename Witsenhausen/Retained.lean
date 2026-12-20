module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Retained energy and the last band in the classical Gaussian control problem.
The numerical reference and margin data follow A. Valafar's global comparison.
The hypotheses expose the energy, reference profile and source mass inputs. -/

open MeasureTheory Set
noncomputable section
namespace Witsenhausen.Retained

def reference : ℝ := 0.166922310095540647682618268095167548812540224030075
def priorUpper : ℝ := 0.1669223100955406476826182680959559264
def energy : ℝ := priorUpper - 5.24e-31 - reference + 2e-52 + 1e-37
def cap : ℝ := 1e-27 / 0.00874 + Real.sqrt ((energy / 2 + 9e-53) / 0.00874)
def band : Set ℝ := Icc 49.441 49.511
def slope : ℝ := 0.08 / 1.85
def anchor : ℝ := 49.4400840507420157937557022706
def line (x : ℝ) : ℝ :=
  54.1218426318845736607520166114 +
    0.1173939480802657946556914699 * (2 * (x - anchor) / (57.55 - anchor) - 1)

theorem cap_bound : cap ^ 2 < 1.6e-29 := by
  have h : Real.sqrt ((energy / 2 + 9e-53) / 0.00874) ≤ 3.9e-15 := by
    apply (Real.sqrt_le_iff).2
    norm_num [energy, priorUpper, reference]
  have h' : 0 ≤ cap := by unfold cap; positivity
  have h'' : cap ≤ 3.91e-15 := by unfold cap; linarith
  nlinarith [sq_le_sq₀ h' (by norm_num : (0 : ℝ) ≤ 3.91e-15) |>.mpr h'']

theorem close_point (μ : Measure ℝ) [IsFiniteMeasure μ] (s S : ℝ → ℝ)
    (mass : 3e-24 ≤ μ.real band)
    (hi : IntegrableOn (fun x => (s x - S x)^2) band μ)
    (profile : (∫ x in band, (s x - S x)^2 ∂μ) ≤ cap^2) :
    ∃ x ∈ band, |s x - S x| < 0.003 := by
  by_contra! h
  have lower : (∫ _x in band, (0.003 : ℝ)^2 ∂μ) ≤
      ∫ x in band, (s x - S x)^2 ∂μ := by
    apply setIntegral_mono_on (integrableOn_const (measure_ne_top μ band))
      hi measurableSet_Icc
    intro x hx

    nlinarith [h x hx, sq_abs (s x - S x)]
  rw [setIntegral_const, smul_eq_mul] at lower
  linarith [cap_bound]

theorem last_action {x b t u v : ℝ} (hx : x ∈ band) (ht : 49.439 < t)
    (hu : b ≤ u) (hu' : u ≤ b + slope * (x - t))
    (hv : |v - line x| ≤ 0.002019) (close : |u - v| < 0.003) :
    53.995 < b ∧ b < 54.012 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hv
  obtain ⟨h3,h4⟩ := abs_lt.mp close
  obtain ⟨h5,h6⟩ := hx
  norm_num [line, anchor, slope] at h1 h2 hu'
  constructor <;> linarith

theorem band_enclosure (μ : Measure ℝ) [IsFiniteMeasure μ] (s S : ℝ → ℝ)
    (mass : 3e-24 ≤ μ.real band)
    (hi : IntegrableOn (fun x => (s x - S x)^2) band μ)
    (profile : (∫ x in band, (s x - S x)^2 ∂μ) ≤ cap^2)
    (ref : ∀ x ∈ band, |S x - line x| ≤ 0.002019)
    {b t : ℝ} (cut : |t - anchor| < 0.0003)
    (hs : ∀ x ∈ band, b ≤ s x ∧ s x ≤ b + slope * (x - t)) :
    53.995 < b ∧ b < 54.012 := by
  obtain ⟨x,hx,he⟩ := close_point μ s S mass hi profile
  have ht := (abs_lt.mp cut).1
  unfold anchor at ht
  exact last_action hx (by linarith : 49.439 < t) (hs x hx).1 (hs x hx).2 (ref x hx) he

def rate : ℝ := 49.439 / 25 - slope * (61.5 - 53.995)

theorem posterior_cap {b g : ℝ} (hb : b < 54.012)
    (hg : g ≤ b + slope / rate) : g < 54.039 := by
  norm_num [rate, slope] at hg
  linarith

theorem density_shift {x h y u v : ℝ} (hx : 49.439 ≤ x) (hh : 0 ≤ h)
    (hy : y ≤ 61.5) (hu : 53.995 ≤ u) (hv : u ≤ v)
    (hl : v - u ≤ slope * h) :
    Real.exp (-((x+h)^2)/50 - (y-v)^2/2) ≤
      Real.exp (-rate*h) * Real.exp (-(x^2)/50 - (y-u)^2/2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold rate
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hh,
    mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ (61.5 - 53.995) - (y-u) by linarith),
    sq_nonneg (v-u), sq_nonneg h]

end Witsenhausen.Retained
