module
public import Witsenhausen.IntegerEntry
public import Witsenhausen.TripleInteger
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed

theorem product_eq (w g : FixedMass) :
    Rational.unpack (product w g) =
    times (unpack w) (times ⟨0.398942280401432,0.398942280401433⟩ (unpack g)) := by
  dsimp only [Rational.unpack, product, times, unpack, scale]
  push_cast
  congr 1 <;> ring


theorem mass_eq (k i v : ℕ) :
    Rational.unpack (mass k i v) =
    localMass (weights (k*(203/6400)) i) (v/160) := by
  rw [mass,product_eq,sourceFactor_eq,gaussian_eq,localMass]

theorem packed_mass (k i v : ℕ) :
    packed (localMass (weights (k*(203/6400)) i) (v/160)) = mass k i v := by
  rw [← mass_eq]
  have h (a : ℕ) : digits 255 ((a:ℚ)/10^255) = a := by
    rw [digits,div_mul_cancel₀ _ (by norm_num),Nat.floor_natCast]
  simp only [packed,Rational.unpack,h]

theorem integer_mesh (k i : ℕ) :
    (Array.ofFn fun j : Fin 719 => mass k i (2*j.val)) =
      intMesh (weights (k*(203/6400)) i) := by
  apply Array.ext
  · simp [intMesh,massMesh,normalMesh]
  intro j h₁ h₂
  simp only [intMesh,massMesh,normalMesh, Array.getElem_ofFn, Array.getElem_map, ← packed_mass]
  unfold localMass
  push_cast
  ring_nf

end Witsenhausen.ChainCertificate.Rational.Fixed
