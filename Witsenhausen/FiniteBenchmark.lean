module
public import Witsenhausen.RationalBenchmark
public import Witsenhausen.CachedDP
public import Witsenhausen.MomentArithmetic
@[expose] public section

/-! Cached finite arithmetic for both endpoints. The lower computation
discards each layer's numerical tables after the transition. Indices
outside a cache fall back to the specified function. -/

namespace Witsenhausen.ChainCertificate.Rational
open DP DP.Cached

def memo {α : Type} (n : ℕ) (f : ℕ → α) : ℕ → α :=
  let v := Vector.ofFn (fun i : Fin n => f i)
  fun i => if h : i < n then v[i] else f i

theorem memo_eq {α : Type} (n : ℕ) (f : ℕ → α) : memo n f = f := by
  funext i
  simp [memo]

def focus {α : Type} (j : ℕ) (f : ℕ → α) (a : α) := fun i => if i = j then a else f i

theorem focus_eq {α : Type} (j : ℕ) (f : ℕ → α) : focus j f (f j) = f := by
  funext i
  unfold focus
  split <;> simp_all

def storeEffort (f : Symbol → ℕ) :=
  let v := Vector.ofFn f
  fun a : Symbol => v[a.val]

def storeTriple (f : ℕ → ℕ → ℕ) := memo 141 fun i => memo 721 (f i)

def storeBin (f : Bin → Bin → ℕ) :=
  let v := Vector.ofFn fun i => Vector.ofFn (f i)
  fun i j : Bin => v[i.val][j.val]

def storeMixed (f : ℕ → Bin → Bin → ℕ) :=
  memo 721 fun t => if 320 ≤ t then storeBin (f t) else f t

theorem storeEffort_eq (f : Symbol → ℕ) : storeEffort f = f := by funext a; simp [storeEffort]
theorem storeTriple_eq (f : ℕ → ℕ → ℕ) : storeTriple f = f := by simp [storeTriple,memo_eq]
theorem storeBin_eq (f : Bin → Bin → ℕ) : storeBin f = f := by funext a b; simp [storeBin]
theorem storeMixed_eq (f : ℕ → Bin → Bin → ℕ) : storeMixed f = f := by
  simp [storeMixed,memo_eq,storeBin_eq]

def cache (T : Tables) (j : ℕ) : Tables :=
  ⟨focus j T.effort (storeEffort (T.effort j)),
    focus j T.binary (if 1 ≤ j then memo 924 (T.binary j) else T.binary j),
    focus j T.left (if 2 ≤ j then storeTriple (T.left j) else T.left j),
    focus j T.right (if 2 ≤ j then storeTriple (T.right j) else T.right j),
    focus j T.mixed (if 2 ≤ j ∧ j < 18 then storeMixed (T.mixed j) else T.mixed j)⟩

theorem cache_eq (T : Tables) (j : ℕ) : cache T j = T := by
  simp [cache,storeEffort_eq,memo_eq,storeTriple_eq,storeMixed_eq,focus_eq]

def run (T : Tables) :=
  finish ((List.range 18).foldl (fun m j => advance (cache T (j+1)) (j+1) m)
    (initial (cache T 0)))

theorem run_eq (T : Tables) : run T = result T := by
  simp only [run,cache_eq]
  exact compute_eq T

def halfValues := memo 41 fun i => min (0.772:ℚ) ((run (nodeTables i):ℚ)/10^12)

def integrateHalf (v : ℕ → ℚ) : ℚ :=
  let a := fun j => v (40-j+(j-40))
  let q : ℚ := 203/6400
  let b := q/2*(∑ j ∈ Finset.range 80, (a j+a (j+1))) - 0.36*(203/80)*q^2/12
  max 0 (b/(5*2.5066283) - (1/100+1/8)*(1/80)^2)

def lowerEndpoint := integrateHalf halfValues

theorem lowerEndpoint_eq : lowerEndpoint = lowerValue := by
  unfold lowerEndpoint halfValues
  rw [memo_eq]
  simp_rw [run_eq]
  rfl

open UpperCertificate.RationalIntegration

def endpoints : ℚ × ℚ := (lowerEndpoint,Dense.bound)

theorem endpoints_correct :
    (endpoints.1:ℝ) ≤ controlMinCost (1/25) 5 ∧ controlMinCost (1/25) 5 ≤ (endpoints.2:ℝ) :=
  ⟨by change (lowerEndpoint:ℝ) ≤ _; rw [lowerEndpoint_eq]; exact lowerValue_le,
    Dense.arithmetic_upper⟩

def numericalCheck (v : ℚ × ℚ) : Bool := decide (0.1561947 < v.1 ∧ v.2 < 0.166922310114)

theorem numericalCheck_sound (h : numericalCheck endpoints = true) :
    0.1561947 < controlMinCost (1/25) 5 ∧ controlMinCost (1/25) 5 < 0.166922310114 := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  have h1 := (Rat.cast_lt (K := ℝ)).mpr hl
  have h2 := (Rat.cast_lt (K := ℝ)).mpr hu
  push_cast at h1 h2
  exact ⟨h1.trans_le endpoints_correct.1,endpoints_correct.2.trans_lt h2⟩

end Witsenhausen.ChainCertificate.Rational
