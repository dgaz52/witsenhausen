module
public import Witsenhausen.IntegerMesh
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed

def product (w g : ℕ × ℕ) : ℕ × ℕ :=
  (w.1 * 398942280401432 * g.1, w.2 * 398942280401433 * g.2)

def mass (k i v : ℕ) := product (sourceFactor k i) (gaussian v)

def piece (A B : ℕ × ℕ) (j : ℕ) : ℕ :=
  A.1 * B.1 * j * j * (3932134400 - j*j) /
    ((A.2 + B.2) * 10^215 * 512000 * 3932160000)

def item (k i j n : ℕ) :=
  piece (mass k (i-1) (gap (j+2*n) 959)) (mass k i (gap (2*n) (959+j))) j

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def entry (k i j : ℕ) := total (item k i j) 960 / 10^28

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

theorem reflected_cell :
    item 0 9 203 480 = 67133630770941826070602557083402310286 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem reflected_entry : entry 0 9 203 = 896967294336 := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed
