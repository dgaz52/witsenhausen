module
public import Witsenhausen.IntegerGaussian
public import Witsenhausen.TripleMesh
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed

def gaussian (v : ℕ) := run (v*v) 51200 56
def gap (a b : ℕ) := (a-b)+(b-a)
def sourceFactor (k i : ℕ) := run (gap (k+i*80) 720 ^ 2 * 203^2) (6400^2 * 50) 56

theorem gaussian_eq (v : ℕ) :
    times ⟨0.398942280401432,0.398942280401433⟩ (unpack (gaussian v)) =
      normal (v / 160) := by
  rw [gaussian, unpack_run _ _ _ (by decide),normal]
  push_cast
  ring_nf

theorem sourceFactor_eq (k i : ℕ) :
    unpack (sourceFactor k i) = weights (k*(203/6400)) i := by
  rw [sourceFactor,unpack_run _ _ _ (by positivity), weights]
  have h : ((gap (k+i*80) 720 : ℕ) : ℚ)^2 = ((k:ℚ)+i*80-720)^2 := by
    rw [gap]
    rcases le_total (k+i*80) 720 with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h]
      push_cast
      ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h]
      push_cast
      ring
  push_cast
  rw [h]
  ring_nf

theorem mesh_eq :
    (Array.ofFn fun i : Fin 719 =>
      times ⟨0.398942280401432,0.398942280401433⟩ (unpack (gaussian (2*i.val)))) =
      normalMesh := by
  unfold normalMesh
  congr 1
  funext i
  rw [gaussian_eq]
  push_cast
  ring_nf

theorem gaussian_at_two :
    13533528323661268 * 10^103 ≤ (gaussian 320).1 ∧
    (gaussian 320).2 ≤ 13533528323661270 * 10^103 := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed
