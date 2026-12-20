module

public import Witsenhausen.GroupedDP
public import Witsenhausen.GridEvaluator

@[expose] public section

/-! Finite benchmark with shared predecessor minima. The cache stores
triple and mixed entries as thunks. An unvisited entry does not need
Gaussian arithmetic in a call-by-need execution. Each layer receives
its own cache. The parameter limit controls predecessor inspections. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Grid.Grouped
open DP DP.Cached

def lazyMemo {α : Type} (n : ℕ) (f : ℕ → α) :=
  let tab := memo n fun i => Thunk.mk (fun _ => f i)
  fun i => (tab i).get

theorem lazyMemo_eq {α : Type} (n : ℕ) (f : ℕ → α) : lazyMemo n f = f := by
  unfold lazyMemo
  rw [memo_eq]
  rfl

def triples (f : ℕ → ℕ → ℕ) := lazyMemo 141 fun g => lazyMemo 721 (f g)

def pairs (f : Bin → Bin → ℕ) :=
  let v := Vector.ofFn fun p => Vector.ofFn fun q => Thunk.mk (fun _ => f p q)
  fun p q : Bin => v[p.val][q.val].get

theorem pairs_eq (f : Bin → Bin → ℕ) : pairs f = f := by
  funext p q
  simp only [pairs,Vector.getElem_ofFn,Fin.eta]
  rfl

def mixed (f : ℕ → Bin → Bin → ℕ) :=
  lazyMemo 721 fun t => pairs (f t)

def layerCache (T : Tables) (j : ℕ) : Tables :=
  ⟨focus j T.effort (storeEffort (T.effort j)),
    focus j T.binary (if 1 ≤ j then memo 924 (T.binary j) else T.binary j),
    focus j T.left (if 2 ≤ j then triples (T.left j) else T.left j),
    focus j T.right (if 2 ≤ j then triples (T.right j) else T.right j),
    focus j T.mixed (if 2 ≤ j ∧ j < 18 then mixed (T.mixed j) else T.mixed j)⟩

theorem layerCache_eq (T : Tables) (j : ℕ) : layerCache T j = T := by
  simp [layerCache,storeEffort_eq,memo_eq,triples,mixed,lazyMemo_eq,pairs_eq,focus_eq]

def solve (limit k : ℕ) :=
  let T := tablesAt k
  DP.Cached.finish ((List.range 18).foldl
    (fun m j => DP.Grouped.move limit (layerCache T (j+1)) (j+1) m)
    (DP.Cached.initial (layerCache T 0)))

theorem solve_eq (limit k : ℕ) : solve limit k = Capped.compute limit (nodeTables k) := by
  simp only [solve,DP.Grouped.move_eq,layerCache_eq,tablesAt_eq]
  rfl

theorem solve_grid (limit k : ℕ) : solve limit k = Grid.solve limit k :=
  (solve_eq limit k).trans (Grid.solve_eq limit k).symm

def bound (limit : ℕ) := Budget.lower (memo 41 (solve limit))

theorem bound_le (limit : ℕ) : (bound limit:ℝ) ≤ controlMinCost (1/25) 5 := by
  rw [bound,show solve limit = Grid.solve limit from funext (solve_grid limit)]
  exact Grid.bound_le limit

theorem lower_of_capped (limit : ℕ)
    (h : ∀ i ≤ 40, nodeValue (40+i) ≤ solve limit i + 220000) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply Budget.lower_of_capped (fun _ => limit)
  simpa only [solve_eq] using h

def checkNode (limit i : ℕ) := decide (nodeValue (40+i) ≤ solve limit i + 220000)

def check (limit : ℕ) := (List.range 41).all (checkNode limit)

theorem check_sound {limit : ℕ} (h : check limit = true) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply lower_of_capped limit
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

end Witsenhausen.ChainCertificate.Rational.Fixed.Grid.Grouped
