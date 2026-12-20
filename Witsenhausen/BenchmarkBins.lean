module
public import Witsenhausen.FiniteBinUpper
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

/-! Exact bin geometry for the benchmark. Odd centers in sixteenth
units run from -799 through 799. -/

def binIndex : Finset ℤ := Finset.Icc (-400) 399

noncomputable def binCenter (j : ℤ) : ℝ := 2*j+1

noncomputable def observationBin (j : ℤ) : Set ℝ :=
  Icc ((binCenter j-1)/16) ((binCenter j+1)/16)

noncomputable def matching (a : ℝ → ℝ) (j : ℤ) : Set ℝ :=
  {x : ℝ | |binCenter j-a x| ≤ 160}

theorem bin_count : binIndex.card = 800 := by
  norm_num [binIndex, Int.card_Icc]

/-- Restricting to the bins accepted by the center test cannot discard
a noise realization of absolute value at most nine. -/
theorem bin_coverage {t c v : ℝ} (ht : |t| ≤ 40) (hc : |c/16-t| ≤ 3/16)
    (hv : |v| ≤ 9) :
    ∃ j ∈ binIndex, |binCenter j-c| ≤ 160 ∧ t+v ∈ observationBin j := by
  let j := ⌊8*(t+v)⌋
  have hl : (j:ℝ) ≤ 8*(t+v) := Int.floor_le _
  have hu : 8*(t+v) < (j:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  have hj : j ∈ binIndex := by
    apply Finset.mem_Icc.mpr
    exact ⟨by exact_mod_cast (show (-400:ℝ) ≤ j by linarith),
      by exact_mod_cast (show (j:ℝ) ≤ 399 by linarith)⟩
  refine ⟨j,hj,?_,?_⟩
  · unfold binCenter
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · unfold observationBin binCenter
    exact ⟨by linarith,by linarith⟩

theorem kernel_offset {t c y : ℝ} (hc : |c/16-t| ≤ 3/16) {j : ℤ}
    (hy : y ∈ observationBin j) :
    |(y-t) - (binCenter j-c)/16| ≤ 1/4 := by
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  obtain ⟨hl,hr⟩ := hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- With the actual 800 bins, the two compact integrals and a
four-trillionth tail allowance suffice for an upper bound. -/
theorem benchmark_bins {f g a : ℝ → ℝ} {L : ℝ}
    (hf : Measurable f) (hg : Measurable g) (ha : Measurable a)
    (hF : ∀ x, |f x| ≤ 40) (hL : ∀ y, |g y| ≤ L)
    (hout : ∀ x, 40 < |x| → f x = 0)
    (hc : ∀ x, |x| ≤ 40 → |a x/16-f x| ≤ 3/16) :
    controlMinCost (1/25) 5 ≤
      (∫ x in Icc (-40:ℝ) 40, sourceDensity x * effort f x) +
      (∑ j ∈ binIndex, ∫ x in Icc (-40:ℝ) 40 ∩ matching a j, sourceDensity x *
        ∫ y in observationBin j, gaussianPDFReal 0 1 (y-f x) * (f x-g y)^2) + 4/10^12 := by
  apply finite_bin_upper binIndex (matching a) observationBin
    (fun _ _ => measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub ha)) measurable_const)
    (fun _ _ => measurableSet_Icc) hf hg hF hL hout
  intro x hx v hv
  exact bin_coverage (hF x) (hc x hx) hv

end UpperCertificate
end Witsenhausen

