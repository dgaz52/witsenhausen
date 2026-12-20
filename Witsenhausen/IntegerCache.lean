module
public import Witsenhausen.BinaryBridge
public import Witsenhausen.FiniteBenchmark
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed

def common := memo 1883 gaussian
def rows (k : ℕ) :=
  let g := common
  memo 19 fun i =>
    let w := sourceFactor k i
    memo 1883 fun v => product w (g v)

theorem rows_eq (k : ℕ) : rows k = mass k := by
  simp only [rows, common, memo_eq]
  rfl

def history (R : ℕ → ℕ → FixedMass) :=
  Array.ofFn fun i : Fin 19 => Array.ofFn fun j : Fin 719 => R i.val (2*j.val)

theorem history_eq (k : ℕ) : history (rows k) = intHistory (node k) := by
  rw [rows_eq]
  simp only [history,intHistory,node,integer_mesh]

def binary (R : ℕ → ℕ → FixedMass) (i j : ℕ) :=
  total (fun n => piece (R (i-1) (gap (j+2*n) 959)) (R i (gap (2*n) (959+j))) j) 960 / 10^28

theorem binary_eq (k i j : ℕ) (hj : j ≤ 923) :
    binary (rows k) i j = binaryQ (node k) i j := by
  rw [rows_eq,← entry_eq k i j hj]
  rfl

def distance (a : DP.Symbol) := if a = 721 then 360 else gap a.val 360

def effort (k i : ℕ) (a : DP.Symbol) :=
  (sourceFactor k i).1 * distance a ^ 2 / (10^108 * 160000)

theorem effort_eq (k i : ℕ) (a : DP.Symbol) : effort k i a = effortQ (node k) i a := by
  rw [effort,← Nat.floor_div_eq_div (K := ℚ),effortQ,node,← sourceFactor_eq]
  dsimp only [unpack,digits,scale]
  congr 1
  unfold distance
  split
  · push_cast; ring
  · push_cast
    rw [gap_sq]
    ring

theorem left_eq (k i g t : ℕ) (hi : i < 19) (hg : g ≤ 140) (ht : t ≤ 720) :
    intLeft (history (rows k)) i g t = leftQ squareQ crossQ (node k) i g t := by
  have hw (j) : FixedAt 120 (weights (node k) j) := fixed_enclose _ _
  rw [history_eq,intLeft,intAt_eq _ _ (by omega),intAt_eq _ _ (by omega),intAt_eq _ _ hi,
    intEntry,intTriple_eq (hw _) (hw _) (hw _) g t hg ht]
  rfl

theorem right_eq (k i g t : ℕ) (hi : i < 19) (hg : g ≤ 140) (ht : t ≤ 720) :
    intRight (history (rows k)) i g t = rightQ squareQ crossQ (node k) i g t := by
  have hw (j) : FixedAt 120 (weights (node k) j) := fixed_enclose _ _
  rw [history_eq,intRight,intAt_eq _ _ hi,intAt_eq _ _ (by omega),intAt_eq _ _ (by omega),
    intEntry,intTriple_eq (hw _) (hw _) (hw _) g t hg ht]
  rfl

end Witsenhausen.ChainCertificate.Rational.Fixed
