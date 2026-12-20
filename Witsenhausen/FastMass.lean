module
public import Witsenhausen.PackedGaussian
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch

def stripe (p : ℕ) := (((2:ℕ)^(128*942)-1)/(2^128-1)*(2^64-1)) <<< (64*p)

set_option maxRecDepth 8192 in
theorem stripe_zero : mask 1883 0 = stripe 0 := by decide +kernel

set_option maxRecDepth 8192 in
theorem stripe_one : mask 1883 1 = stripe 1 := by decide +kernel

def fastMass (k i : ℕ) :=
  let c := lane (gap (k+i*80) 720) wordW
  let f := fun p => Nat.land (Nat.shiftRight (Nat.mul (Nat.land wordG (stripe p)) c) 64) (stripe p)
  Nat.lor (f 0) (f 1)

theorem fastMass_eq (k i : ℕ) : fastMass k i = massWord k i := by
  simp only [fastMass,massWord,column,half,stripe_zero,stripe_one]

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
