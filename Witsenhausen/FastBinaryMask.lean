module
public import Witsenhausen.FastBinaryPacked
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
open Batch

noncomputable def masked (a b j : Nat) :=
  let s := Nat.mul 64 j
  Nat.rec (motive := fun _ => Nat) 0
    (fun n acc =>
      let u := Nat.add (Nat.mul 128 n) 64
      let v := Nat.add (Nat.sub s u) (Nat.sub u s)
      let w := Nat.add s u
      let x := Nat.land (Nat.shiftRight a v) 18446744073709551615
      let y := Nat.land (Nat.shiftRight b w) 18446744073709551615
      let z := Nat.land (Nat.shiftRight a w) 18446744073709551615
      let t := Nat.land (Nat.shiftRight b v) 18446744073709551615
      Nat.add acc (Nat.add (Nat.div (Nat.mul x y) (Nat.add (Nat.add x y) 4096))
        (Nat.div (Nat.mul z t) (Nat.add (Nat.add z t) 4096)))) (radius j) * scale j / (den * 10^6) - 1

theorem masked_eq (a b j : ℕ) : masked a b j = packed a b j := by
  have hm (x u : ℕ) : Nat.land (Nat.shiftRight x (64*u)) 18446744073709551615 = lane u x :=
    Nat.and_two_pow_sub_one_eq_mod _ 64
  unfold masked packed packedTotal
  have h (n acc : ℕ) :
      let s := Nat.mul 64 j
      let u := Nat.add (Nat.mul 128 n) 64
      let v := Nat.add (Nat.sub s u) (Nat.sub u s)
      let w := Nat.add s u
      let x := Nat.land (Nat.shiftRight a v) 18446744073709551615
      let y := Nat.land (Nat.shiftRight b w) 18446744073709551615
      let z := Nat.land (Nat.shiftRight a w) 18446744073709551615
      let t := Nat.land (Nat.shiftRight b v) 18446744073709551615
      Nat.add acc (Nat.add (Nat.div (Nat.mul x y) (Nat.add (Nat.add x y) 4096))
        (Nat.div (Nat.mul z t) (Nat.add (Nat.add z t) 4096))) = Nat.add acc (packedPair a b j n) := by
    dsimp only
    have hv : Nat.add (Nat.sub (Nat.mul 64 j) (Nat.add (Nat.mul 128 n) 64))
      (Nat.sub (Nat.add (Nat.mul 128 n) 64) (Nat.mul 64 j)) = 64 * gap j (2*n+1) := by
      change 64*j-(128*n+64)+(128*n+64-64*j) = _
      unfold gap
      omega
    have hw : Nat.add (Nat.mul 64 j) (Nat.add (Nat.mul 128 n) 64) = 64 * (j+(2*n+1)) := by
      change 64*j+(128*n+64) = _
      omega
    rw [hv,hw,hm,hm,hm,hm]
    rfl
  dsimp only
  simp only [h]

theorem masked_le {a b : ℕ} {M : ℕ → ℕ → FixedMass} {i : ℕ}
    (ha : covers a (M (i-1))) (hb : covers b (M i)) (j : ℕ) :
    masked a b j ≤ binary18 M i j := by
  rw [masked_eq]
  exact packed_le ha hb j

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
