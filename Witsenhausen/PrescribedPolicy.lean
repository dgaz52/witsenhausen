module
public import Witsenhausen.CountScore
public import Witsenhausen.ExecutableSolution
public import Witsenhausen.OptimalStrategiesAndCost
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Algebra.Order.Archimedean
@[expose] public section

/-! A prescribed pair using countable scalar operations on the compact decoder family. -/
noncomputable section
open Set MeasureTheory
namespace Witsenhausen.PhysicalSelection

def obs (i : ℕ) : ℝ := ((Encodable.decode i : Option ℚ).getD 0 : ℚ)

theorem obs_dense : DenseRange obs := by
  apply (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).mono
  rintro _ ⟨q,rfl⟩
  exact ⟨Encodable.encode q, by simp [obs]⟩

theorem obs_set : Dense (range obs) := obs_dense

def readout (k σ : ℝ) (d : ℕ → C) (i : ℕ) : ℝ :=
  countScore d (probes k σ obs) (i+1) (probes k σ obs (i+1))

def estimate (k σ : ℝ) (d : ℕ → C) : ℝ → ℝ :=
  obs_set.extend (fun y : range obs => readout k σ d (Classical.choose y.property))

def firstState (k σ : ℝ) (d : ℕ → C) (x : ℝ) : ℝ :=
  sInf {t | IsMinOn (condLoss k
    (fun u => ∫ v : ℝ, (u-estimate k σ d (u+v))^2 ∂stdGauss) x) univ t}

def value (k σ : ℝ) (d : ℕ → C) : ℝ :=
  countScore d (probes k σ obs) 0 (probes k σ obs 0)

theorem prescribed {k σ : ℝ} (hk : 0 < k) (hs : 0 ≤ σ) {d : ℕ → C}
    (hd : DenseRange d) :
    IsOptimal k σ (firstState k σ d) (estimate k σ d) ∧
    witsCost k σ (firstState k σ d) (estimate k σ d) = value k σ d ∧
    ∀ a b, Admissible σ a b →
      witsCost k σ (firstState k σ d) (estimate k σ d) ≤ witsCost k σ a b := by
  letI : Nonempty C := codeCube_nonempty.to_subtype
  letI : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_codeCube
  let q := probes k σ obs
  have hB : 0 ≤ 2+2*σ := by linarith
  have hq (n : ℕ) : Continuous (q n) := by
    cases n with
    | zero => exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_M_val hk hB σ (2+2*σ+2*σ^2))
    | succ i => exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_g_c_code (2+2*σ) (2+2*σ+2*σ^2) (obs i))
  obtain ⟨z,⟨hz,ho,he,hall⟩,_⟩ := canonical hk hs obs_dense
  have hread (i : ℕ) : z.2 (obs i) = readout k σ d i := by
    exact (hz.2.1 i).trans (countScore_eq hd hq (i+1) _ (hq (i+1))).symm
  have hg : estimate k σ d = z.2 := by
    unfold estimate
    refine obs_set.extend_unique ?_ hz.1
    intro y
    have hi : obs (Classical.choose y.property) = y.val := Classical.choose_spec y.property
    exact (congrArg z.2 hi.symm).trans (hread _)
  have hf : firstState k σ d = z.1 := by
    funext x
    unfold firstState
    rw [hg]
    exact (hz.2.2 x).symm
  rw [hf,hg]
  exact ⟨ho,he.trans (countScore_eq hd hq 0 _ (hq 0)).symm,hall⟩

def codes : ℕ → C :=
  letI : Nonempty C := codeCube_nonempty.to_subtype
  TopologicalSpace.denseSeq C

theorem codes_dense : DenseRange codes := by
  letI : Nonempty C := codeCube_nonempty.to_subtype
  exact TopologicalSpace.denseRange_denseSeq C

def state := firstState (1/25) 5 codes
def decoder := estimate (1/25) 5 codes
def exactCost := value (1/25) 5 codes

theorem benchmark_global :
    IsOptimal (1/25) 5 state decoder ∧
    witsCost (1/25) 5 state decoder = exactCost ∧
    ∀ a b, Admissible 5 a b → witsCost (1/25) 5 state decoder ≤ witsCost (1/25) 5 a b :=
  prescribed (by norm_num : (0:ℝ) < 1/25) (by norm_num : (0:ℝ) ≤ 5) codes_dense


def firstAction (x : ℝ) := state x - x
def secondAction (y : ℝ) := -decoder y

def stageValue (p : ℕ) : ℝ := ((Numeric.solve (1/25) 5 p).cost : ℝ)

/-- The prescribed additive controls attain the exact series value and
dominate every admissible competitor, including nonmonotone ones. -/
theorem optimal_controls :
    controlAdmissible 5 firstAction secondAction ∧
    controlCost (1/25) 5 firstAction secondAction = exactCost ∧
    exactCost = controlMinCost (1/25) 5 ∧
    exactCost = stageValue 1 + ∑' p : ℕ, (stageValue (p+2) - stageValue (p+1)) ∧
    (∀ p : ℕ, 1 ≤ p → |stageValue p - exactCost| ≤ (2:ℝ)^(-(p:ℤ))) ∧
    ∀ a b, controlAdmissible 5 a b → exactCost ≤ controlCost (1/25) 5 a b := by
  have hf : (fun x => x + firstAction x) = state := by
    funext x
    unfold firstAction
    ring
  have hg : (fun y => -secondAction y) = decoder := by
    funext y
    exact neg_neg _
  obtain ⟨⟨ha,hm⟩,hv,hall⟩ := benchmark_global
  have he : exactCost = controlMinCost (1/25) 5 := by
    rw [controlMinCost_eq_JStar]
    exact hv.symm.trans hm
  have hq : controlMinCost ((1/25:ℚ):ℝ) ((5:ℚ):ℝ) = exactCost := by
    rw [he]
    norm_num
  have h := Numeric.solve_correct (1/25) 5 (by norm_num) (by norm_num)
  refine ⟨?_,?_,he,?_,?_,?_⟩
  · rw [controlAdmissible_iff,hf,hg]
    exact ha
  · rw [controlCost_eq_witsCost,hf,hg]
    exact hv
  · exact (h.2.2.1.trans hq).symm
  · intro p hp
    have ht := h.1 p hp
    rw [hq] at ht
    exact ht
  · intro a b hab
    rw [controlAdmissible_iff] at hab
    rw [controlCost_eq_witsCost]
    exact hv.symm.le.trans (hall _ _ hab)

end Witsenhausen.PhysicalSelection
