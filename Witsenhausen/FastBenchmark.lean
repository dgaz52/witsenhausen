module
public import Witsenhausen.IntegerCache
public import Witsenhausen.KnotTolerance
public import Witsenhausen.MixedInteger
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed
open DP DP.Cached

def fastTables (k : ℕ) : Tables :=
  let R := rows k
  let H := history R
  let T := nodeTables k
  ⟨effort k,
    fun i j => if j ≤ 923 then binary R i j else T.binary i j,
    fun i g t => if i < 19 ∧ g ≤ 140 ∧ t ≤ 720 then intLeft H i g t else T.left i g t,
    fun i g t => if i < 19 ∧ g ≤ 140 ∧ t ≤ 720 then intRight H i g t else T.right i g t,
    fun i j p q => if 1 ≤ i ∧ 320 ≤ j then mixUsing R i j p q else T.mixed i j p q⟩

theorem fastTables_eq (k : ℕ) : fastTables k = nodeTables k := by
  have hb (i j : ℕ) (hj : j ≤ 923) : binary (rows k) i j = (nodeTables k).binary i j :=
    binary_eq k i j hj
  have hl (i g t : ℕ) (h : i < 19 ∧ g ≤ 140 ∧ t ≤ 720) :
      intLeft (history (rows k)) i g t = (nodeTables k).left i g t :=
    left_eq k i g t h.1 h.2.1 h.2.2
  have hr (i g t : ℕ) (h : i < 19 ∧ g ≤ 140 ∧ t ≤ 720) :
      intRight (history (rows k)) i g t = (nodeTables k).right i g t :=
    right_eq k i g t h.1 h.2.1 h.2.2
  have hm (i j : ℕ) (p q : Bin) (h : 1 ≤ i ∧ 320 ≤ j) :
      mixUsing (rows k) i j p q = (nodeTables k).mixed i j p q := by
    rw [rows_eq]
    exact mixEntry_eq k i j p q h.1 h.2
  have he : effort k = (nodeTables k).effort := funext fun i => funext (effort_eq k i)
  unfold fastTables
  dsimp only
  rw [he]
  conv_rhs => change Tables.mk (nodeTables k).effort (nodeTables k).binary (nodeTables k).left (nodeTables k).right (nodeTables k).mixed
  congr 1
  · funext i j; split <;> [apply hb; rfl]; assumption
  · funext i g t; split <;> [apply hl; rfl]; assumption
  · funext i g t; split <;> [apply hr; rfl]; assumption
  · funext i j p q; split <;> [apply hm; rfl]; assumption

def evaluate (limit k : ℕ) :=
  let T := fastTables k
  Cached.finish ((List.range 18).foldl
    (fun m j => Capped.move limit (cache T (j+1)) (j+1) m) (initial (cache T 0)))

theorem evaluate_eq (limit k : ℕ) :
    evaluate limit k = Capped.compute limit (nodeTables k) := by
  simp only [evaluate, cache_eq, fastTables_eq]
  rfl

def numericalLower (limit : ℕ) := Budget.lower (memo 41 (evaluate limit))

theorem numericalLower_le (limit : ℕ) :
    (numericalLower limit:ℝ) ≤ controlMinCost (1/25) 5 := by
  rw [numericalLower,memo_eq]
  apply Budget.lower_le
  intro k _
  rw [evaluate_eq]
  exact Capped.compute_le _ _

theorem enough (limit : ℕ)
    (h : ∀ k ≤ 40, nodeValue (40+k) ≤ evaluate limit k + 220000) :
    0.1561947 < controlMinCost (1/25) 5 := by
  apply Budget.lower_of_capped (fun _ => limit)
  simpa only [evaluate_eq] using h

end Witsenhausen.ChainCertificate.Rational.Fixed
