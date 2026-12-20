module
public import Witsenhausen.GroupedBenchmark
@[expose] public section

/-! Sparse interaction tables for the chain certificate.

Dropping a nonnegative charge preserves the lower bound on each concrete
path. This argument does not require monotonicity of the search algorithm
in its input table. -/

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Grid.Sparse
open DP DP.Cached

def keepTriple (g t : ℕ) : Bool :=
  decide (g ≤ 27 ∧ (t ≤ 27 ∨ (400 ≤ t ∧ t ≤ 640)))

def keepMixed (t : ℕ) (p q : Bin) : Bool :=
  decide (400 ≤ t ∧ t ≤ 600 ∧ p.val ≤ 3 ∧ q.val ≤ 3)

def restrict (T : Tables) : Tables :=
  { T with
    left := fun i g t => if keepTriple g t then T.left i g t else 0
    right := fun i g t => if keepTriple g t then T.right i g t else 0
    mixed := fun i t p q => if keepMixed t p q then T.mixed i t p q else 0 }

theorem triple_le (T : Tables) (j : ℕ) (g t : ℤ) :
    triple (restrict T) j g t ≤ triple T j g t := by
  simp only [triple,restrict]
  split_ifs <;> omega

theorem four_le (T : Tables) (j : ℕ) (g t : ℤ) (q : Option Bin) :
    four (restrict T) j g t q ≤ four T j g t q := by
  simp only [four,restrict]
  split
  · cases bucket g <;> cases q <;> simp
    split <;> simp
  · exact le_rfl

theorem path_le (T : Tables) (s : ℕ → Symbol) (n : ℕ) :
    pathCost (restrict T) s n ≤ pathCost T s n := by
  apply Nat.add_le_add le_rfl
  refine Finset.sum_le_sum fun j _ => ?_
  exact Nat.add_le_add (Nat.add_le_add (triple_le _ _ _ _) (four_le _ _ _ _ _)) le_rfl

def solve (limit k : ℕ) :=
  let T := restrict (tablesAt k)
  DP.Cached.finish ((List.range 18).foldl
    (fun m j => DP.Grouped.move limit (Grid.Grouped.layerCache T (j+1)) (j+1) m)
    (DP.Cached.initial (Grid.Grouped.layerCache T 0)))

theorem solve_eq (limit k : ℕ) :
    solve limit k = Capped.compute limit (restrict (nodeTables k)) := by
  simp only [solve,DP.Grouped.move_eq,Grid.Grouped.layerCache_eq,tablesAt_eq]
  rfl

theorem solve_valid (limit k : ℕ) : Budget.Valid (solve limit k) (nodeTables k) := by
  rw [solve_eq]
  exact fun s hs => (Capped.compute_le _ _ s hs).trans (path_le _ s 18)

def bound (limit : ℕ) := Budget.lower (memo 41 (solve limit))

theorem bound_le (limit : ℕ) : (bound limit:ℝ) ≤ controlMinCost (1/25) 5 := by
  rw [bound,memo_eq]
  exact Budget.lower_le _ (fun k _ => solve_valid limit k)

theorem lower_of_close (limit : ℕ)
    (h : ∀ i ≤ 40, nodeValue (40+i) ≤ solve limit i + 220000) :
    0.1561947 < controlMinCost (1/25) 5 :=
  Budget.lower_of_close (T := solve limit) h (fun i _ => solve_valid limit i)

def checkNode (limit i : ℕ) := decide (nodeValue (40+i) ≤ solve limit i + 220000)

def check (limit : ℕ) := (List.range 41).all (checkNode limit)

theorem check_sound {limit : ℕ} (h : check limit = true) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply lower_of_close limit
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

/-! The number of quadrature cells in one full materialization at one node,
counting each paired square and cross evaluation as a single triple cell. -/

def smallWindow := Finset.Icc (0:ℕ) 27
def largeWindow := Finset.Icc (400:ℕ) 640
def mixedWindow := Finset.Icc (400:ℕ) 600
def binWindow := Finset.Icc (0:ℕ) 3

theorem triple_windows (g t : ℕ) : keepTriple g t = true ↔
    g ∈ smallWindow ∧ (t ∈ smallWindow ∨ t ∈ largeWindow) := by
  simp [keepTriple,smallWindow,largeWindow]

theorem mixed_windows (t : ℕ) (p q : Bin) : keepMixed t p q = true ↔
    t ∈ mixedWindow ∧ p.val ∈ binWindow ∧ q.val ∈ binWindow := by
  simp [keepMixed,mixedWindow,binWindow,and_assoc]

def tripleCells (g s l : Finset ℕ) :=
  2*17*g.card*(s.card*160+l.card*140)

def mixedCells (m b : Finset ℕ) :=
  16*m.card*b.card^2*240

theorem counts :
    tripleCells smallWindow smallWindow largeWindow = 36385440 ∧
    mixedCells mixedWindow binWindow = 12349440 ∧
    tripleCells (Finset.Icc 0 140) (Finset.Icc 0 140) (Finset.Icc 240 720) = 430980600 ∧
    mixedCells (Finset.Icc 320 720) (Finset.Icc 0 7) = 98549760 := by
  norm_num [tripleCells,mixedCells,smallWindow,largeWindow,mixedWindow,binWindow,Nat.card_Icc]

end Witsenhausen.ChainCertificate.Rational.Fixed.Grid.Sparse
