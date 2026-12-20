module
public import Witsenhausen.SmallBenchmark
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

def clipped (f : ℕ → ℕ) (j : ℕ) :=
  min 772000000000 (f (40-j+(j-40)))

def doubled (f : ℕ → ℕ) :=
  total (fun j => clipped f j + clipped f (j+1)) 80

theorem clipped_eq (f : ℕ → ℕ) (j : ℕ) :
    Budget.reflected f j = (clipped f j:ℚ)/10^12 := by
  rw [Budget.reflected,Budget.clippedNode,clipped,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℚ) ≤ 10^12)]
  norm_num

theorem area_eq (f : ℕ → ℕ) :
    Budget.area f = 203/6400/2 * ((doubled f:ℚ)/10^12) - 0.36*(203/80)*(203/6400)^2/12 := by
  simp only [Budget.area,doubled,total_eq,clipped_eq,Nat.cast_sum,Nat.cast_add,
    Finset.sum_div,add_div]

/- Candidate values for comparison. Their weighted sum is verified separately
from the path inequalities required for the lower bound. -/
def candidateValues : List ℕ := [
  771673280252,
  771666979562,
  771662323970,
  771659277583,
  771654494269,
  771651456931,
  771645580664,
  771640261182,
  771637064923,
  771635821870,
  771632601989,
  771627736269,
  771621624369,
  771617655757,
  771615845951,
  771615672752,
  771612653969,
  771606072725,
  771601665433,
  771599437583,
  771599394154,
  771599660870,
  771594530229,
  771589515521,
  771586698410,
  771586083232,
  771587673795,
  771586462096,
  771581134985,
  771578018658,
  771577115950,
  771578429275,
  771580066248,
  771576489577,
  771573378928,
  771571991292,
  771572826530,
  771575885090,
  771574691697,
  771571766871,
  771570637024]

def candidateAt (k : ℕ) := candidateValues[k]?.getD 0

set_option maxRecDepth 4096 in
theorem candidate_total : doubled candidateAt = 123457071999188 := by decide +kernel

theorem candidate_value :
    Budget.lower candidateAt = 50114842688307203 / 320848422400000000 := by
  rw [Budget.lower,area_eq,candidate_total]
  norm_num

theorem doubled_mono {f g : ℕ → ℕ} (h : ∀ i ≤ 40, f i ≤ g i) :
    doubled f ≤ doubled g := by
  have hc (j : ℕ) (hj : j ≤ 80) : clipped f j ≤ clipped g j :=
    min_le_min le_rfl (h _ (by omega))
  rw [doubled,doubled,total_eq,total_eq]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact Nat.add_le_add (hc _ (by omega)) (hc _ (by omega))

theorem weighted_lower {limit : ℕ} (h : doubled candidateAt ≤ doubled (solve limit)) :
    (50114842688307203:ℝ)/320848422400000000 ≤ controlMinCost (1/25) 5 := by
  have h' : Budget.lower candidateAt ≤ bound limit := by
    rw [bound,memo_eq,Budget.lower,Budget.lower,area_eq,area_eq]
    gcongr
  rw [candidate_value] at h'
  have he := (Rat.cast_le (K := ℝ)).mpr h'
  push_cast at he
  exact he.trans (bound_le limit)

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
