module
public import Witsenhausen.SmallMixed
public import Witsenhausen.SmallEffort
public import Witsenhausen.TableMonotonicity
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small
open DP

def charges (k : ℕ) : Tables :=
  let M := smallRows k
  ⟨move18 k,
    fun i j => if j ≤ 923 then binary18 M i j else 0,
    left18 M, right18 M,
    fun i j p q => if 1 ≤ i ∧ 320 ≤ j then mix18 M i j p q else 0⟩

theorem charges_valid (k : ℕ) : Dominated (charges k) (nodeTables k) := by
  unfold charges
  rw [smallRows_eq]
  refine ⟨move18_le k,?_,left18_le k,right18_le k,?_⟩
  · intro i j
    dsimp only
    split
    · exact binary18_le k i j (by assumption)
    · exact Nat.zero_le _
  · intro i j p q
    dsimp only
    split
    · rename_i h
      exact mix18_le k i j p q h.1 h.2
    · exact Nat.zero_le _

def solve (limit k : ℕ) :=
  let T := Grid.Sparse.restrict (charges k)
  DP.Cached.finish ((List.range 18).foldl
    (fun m j => DP.Grouped.move limit (Grid.Grouped.layerCache T (j+1)) (j+1) m)
    (DP.Cached.initial (Grid.Grouped.layerCache T 0)))

theorem solve_valid (limit k : ℕ) : Budget.Valid (solve limit k) (nodeTables k) := by
  simp only [solve,DP.Grouped.move_eq,Grid.Grouped.layerCache_eq]
  exact (charges_valid k).sparse.capped limit

def bound (limit : ℕ) := Budget.lower (memo 41 (solve limit))

theorem bound_le (limit : ℕ) : (bound limit:ℝ) ≤ controlMinCost (1/25) 5 := by
  rw [bound,memo_eq]
  exact Budget.lower_le _ (fun k _ => solve_valid limit k)

def checkNode (limit i : ℕ) := decide (nodeValue (40+i) ≤ solve limit i + 220000)

def check (limit : ℕ) := (List.range 41).all (checkNode limit)

theorem check_sound {limit : ℕ} (h : check limit = true) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply Budget.lower_of_close (T := solve limit) _ (fun i _ => solve_valid limit i)
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
