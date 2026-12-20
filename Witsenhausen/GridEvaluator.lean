module
public import Witsenhausen.GaussianTable
public import Witsenhausen.SourceTable
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Grid
open DP DP.Cached

def weightAt (k i : ℕ) := sourceTable (gap (k+i*80) 720)

theorem weightAt_eq (k i : ℕ) : weightAt k i = sourceFactor k i := by
  rw [weightAt,sourceTable_eq]
  rfl

theorem weight_range (k i : ℕ) (hk : k ≤ 40) (hi : i < 19) : gap (k+i*80) 720 < 761 := by
  unfold gap
  omega

theorem binary_range (j n : ℕ) (hj : j ≤ 923) (hn : n < 960) :
    gap (j+2*n) 959 < 1883 ∧ gap (2*n) (959+j) < 1883 := by
  unfold gap
  omega

def lattice := memo 1883 gaussianTable
def tableRows (k : ℕ) :=
  let g := lattice
  memo 19 fun i =>
    let w := weightAt k i
    memo 1883 fun v => product w (g v)

theorem tableRows_eq (k : ℕ) : tableRows k = rows k := by
  simp only [tableRows, lattice, weightAt_eq, gaussianTable_eq, rows, common]

def movement (k i : ℕ) :=
  let w := (weightAt k i).1
  fun a => w * distance a ^ 2 / (10^108 * 160000)

def tablesAt (k : ℕ) : Tables :=
  let R := tableRows k
  let H := history R
  let T := nodeTables k
  ⟨movement k,
    fun i j => if j ≤ 923 then binary R i j else T.binary i j,
    fun i g t => if i < 19 ∧ g ≤ 140 ∧ t ≤ 720 then intLeft H i g t else T.left i g t,
    fun i g t => if i < 19 ∧ g ≤ 140 ∧ t ≤ 720 then intRight H i g t else T.right i g t,
    fun i j p q => if 1 ≤ i ∧ 320 ≤ j then mixUsing R i j p q else T.mixed i j p q⟩

theorem tablesAt_eq (k : ℕ) : tablesAt k = nodeTables k := by
  have h : movement k = effort k := by funext i a; simp only [movement,weightAt_eq,effort]
  rw [← fastTables_eq k]
  unfold tablesAt
  rw [tableRows_eq,h]
  rfl

def solve (limit k : ℕ) :=
  let T := tablesAt k
  Cached.finish ((List.range 18).foldl
    (fun m j => Capped.move limit (cache T (j+1)) (j+1) m) (initial (cache T 0)))

theorem solve_eq (limit k : ℕ) : solve limit k = Capped.compute limit (nodeTables k) := by
  simp only [solve,cache_eq,tablesAt_eq]
  rfl

def bound (limit : ℕ) := Budget.lower (memo 41 (solve limit))

theorem bound_le (limit : ℕ) : (bound limit:ℝ) ≤ controlMinCost (1/25) 5 := by
  rw [bound,memo_eq]
  apply Budget.lower_le
  intro k _
  rw [solve_eq]
  exact Capped.compute_le _ _

theorem checked_effort : effortQ 0 9 0 = 810000000000 := by
  have h : movement 0 9 0 = 810000000000 := by decide +kernel
  have e : movement 0 9 0 = effort 0 9 0 := by rw [movement,weightAt_eq]; rfl
  rw [e, effort_eq] at h
  simpa [node] using h

end Witsenhausen.ChainCertificate.Rational.Fixed.Grid
