module
public import Witsenhausen.IntegerMass
public import Witsenhausen.IntegerBinary
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed

def node (k : ℕ) := (k:ℚ)*(203/6400)

theorem mass_gap (k i a b : ℕ) :
    Rational.unpack (mass k i (gap a b)) =
    localMass (weights (node k) i) (((a:ℚ)-b)/160) := by
  rw [mass_eq, localMass, normal_gap]
  rfl

theorem item_eq (k i j n : ℕ) (hj : j ≤ 923) :
    (item k i j n:ℚ) / 10^40 =
      binaryQCell (weights (node k) (i-1)) (weights (node k) i)
        (j/80) (j/80/2-6+n*(1/80)+1/80/2) := by
  have h (A B : FixedMass) :
      piece A B j =
      digits 40 (1/80 * (ratio (Rational.unpack A) ⟨0,0⟩ (Rational.unpack B) *
        ((j:ℚ)/80)^2) * (1-(1+((j:ℚ)/80)^2/4)*(1/80)^2/24)) :=
    piece_eq A.1 A.2 B.1 B.2 j hj
  rw [item,h,mass_gap,mass_gap,binaryQCell,down]
  push_cast
  ring_nf

theorem entry_eq (k i j : ℕ) (hj : j ≤ 923) :
    entry k i j = binaryQ (node k) i j := by
  rw [entry,finish,binaryQ]
  simp_rw [item_eq k i j _ hj]

theorem central_binary : binaryQ 0 9 203 = 896967294336 := by
  simpa [node] using (entry_eq 0 9 203 (by decide)).symm.trans reflected_entry

theorem valid_binary (k : ℕ) (T : DP.Tables) :
    BinaryBound (node k) {T with binary := entry k} := by
  intro i hi j hj
  dsimp only
  rw [entry_eq k _ _ hj]
  exact binaryQ_bound (node k) T i hi j hj

end Witsenhausen.ChainCertificate.Rational.Fixed
