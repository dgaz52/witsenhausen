module
public import Witsenhausen.TripleWord
public import Witsenhausen.PotentialTest
public import Witsenhausen.LayerFees
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Triples
open DP Batch

def extract (x i j : ℕ) := Nat.land (Nat.shiftRight x
    (Nat.add (Nat.sub i j) (Nat.sub j i))) 18446744073709551615

theorem extract_eq (x i j : ℕ) : extract x (64*i) (64*j) = Tri.atWord (Fixed.gap i j) x := by
  unfold extract Tri.atWord Fixed.gap
  change Nat.land (Nat.shiftRight x (64*i-64*j+(64*j-64*i))) _ =
    Nat.land (Nat.shiftRight x (64*(i-j+(j-i)))) _
  rw [mul_add,Nat.mul_sub,Nat.mul_sub]

noncomputable def sweep (U A C g t start count : ℕ) :=
  let left := if 160 ≤ t then 0 else 40960
  let right := Nat.add left (Nat.mul 128 t)
  let delta := Nat.mul 128 g
  let off := Nat.add 256 (Nat.mul 512 start)
  let s := Tri.sq t
  let z := Tri.cr g t
  Nat.rec (motive := fun _ => ℕ) 0 (fun n acc =>
    let r := Nat.add off (Nat.mul 512 n)
    let a := extract U (Nat.add r delta) left
    let b := extract A r left
    let c := extract C r right
    let y := Nat.div (Nat.mul a c) (Nat.add (Nat.add (Nat.add a b) c) 6144)
    Nat.add acc (Nat.add (Nat.mul s (Nat.div (Nat.mul y c) (Nat.add (Nat.add b c) 4096)))
      (Nat.mul z y))) count

theorem sweep_eq (U A C g t start count : ℕ) :
    sweep U A C g t start count = Tri.weighted U A C g t start count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    let r := 8*(start+n)+4
    let l := if 160 ≤ t then 0 else 640
    have e : Nat.add (Nat.add 256 (Nat.mul 512 start)) (Nat.mul 512 n) = 64*r := by
      change 256+512*start+512*n = _
      unfold r; omega
    have el : (if 160 ≤ t then 0 else 40960) = 64*l := by unfold l;split <;>rfl
    have ed : Nat.add (64*r) (Nat.mul 128 g) = 64*(r+2*g) := by
      change 64*r+128*g = _; omega
    have er : Nat.add (64*l) (Nat.mul 128 t) = 64*(l+2*t) := by
      change 64*l+128*t = _; omega
    unfold sweep at ih ⊢
    dsimp only at ih ⊢
    rw [ih]
    simp only [e,el,ed,er,extract_eq]
    rfl

noncomputable def piece (k u a b g t code : ℕ) :=
  let start := code % 256
  let count := code / 256
  if code = 0 then 0 else
  if Grid.Sparse.keepTriple g t && decide (start+count ≤ Tri.length t) then
    Tri.price g t (sweep (fastMass k u) (fastMass k a) (fastMass k b) g t start count)
  else 0

theorem piece_le {k u a b : ℕ} (hk : k ≤ 40) (hu : u < 19) (ha : a < 19) (hb : b < 19)
    (g t code : ℕ) : piece k u a b g t code ≤
      (if Grid.Sparse.keepTriple g t then
        if g ≤ 140 ∧ t ≤ 720 then triple18 (smallRows k) u a b g t else 0
      else 0) := by
  unfold piece
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [ite_eq_left h.1]
    simp only [Grid.Sparse.keepTriple,decide_eq_true_eq] at h
    rw [ite_eq_left (by omega : g ≤ 140 ∧ t ≤ 720),sweep_eq,smallRows_eq]
    exact Tri.take_le hk hu ha hb h.1.1 h.1.2 _ _ h.2
  · exact Nat.zero_le _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Triples
