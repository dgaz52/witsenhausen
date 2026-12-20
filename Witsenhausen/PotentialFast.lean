module
public import Witsenhausen.PotentialMixed
public import Witsenhausen.FastMass
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Mixed
open DP Batch

def atLane (i x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (Nat.mul 64 i)) 18446744073709551615

def lowCost (a b c d u v t : ℕ) :=
  let z := Nat.add (Nat.add c 2048) (Nat.add d 2048)
  let f := Nat.add z (Nat.add u 2048)
  let h := Nat.add z (Nat.add v 2048)
  let e := Nat.add f (Nat.add v 2048)
  let ab := Nat.add a b
  let x := Nat.mul (Nat.div (Nat.mul (Nat.mul 2 a) b) e) ab
  let y := Nat.mul (Nat.div (Nat.mul u b) e) (Nat.add b (Nat.mul 2 a))
  let n := Nat.mul (Nat.div (Nat.mul v a) e) (Nat.add a (Nat.mul 2 b))
  let m := Nat.mul (Nat.div (Nat.mul u v) e) ab
  let top := Nat.add (Nat.add (Nat.add x y) n) m
  let step := Nat.div (Nat.mul (Nat.div top z) u) f
  let z' := Nat.div (Nat.mul step v) h
  let t' := Nat.sub t 1
  Nat.div (Nat.mul z' (Nat.mul t' t')) 512000

def lower (a b u v t n p q : ℕ) : ℕ :=
  let l := Nat.sub (Nat.add t (Nat.mul 2 n)) 239
  let r := Nat.sub (Nat.add t 239) (Nat.mul 2 n)
  lowCost (atLane (Nat.add l 2) a) (atLane (Nat.add r 2) b)
    (atLane (Nat.sub l 2) a) (atLane (Nat.sub r 2) b)
    (atLane (Nat.add l p) u) (atLane (Nat.add r q) v) t

def run (a b u v t x y r : ℕ) :=
  let lo := Nat.sub 120 r
  Nat.div (Nat.rec (motive := fun _ => ℕ) 0
    (fun n acc => Nat.add acc (lower a b u v t (Nat.add lo n) x y)) (Nat.mul 2 r)) 1000000

def fastCharge (k i t : ℕ) (p q : Bin) (r : ℕ) :=
  let a := fastMass k (i-1)
  let b := fastMass k i
  let u := fastMass k (i-2)
  let v := fastMass k (i+1)
  run a b u v t (offset p) (offset q) r

theorem atLane_eq (i x : ℕ) : atLane i x = lane i x := by
  exact Nat.and_two_pow_sub_one_eq_mod (x >>> (64*i)) 64

theorem lowCost_eq (a b c d u v t : ℕ) :
    lowCost a b c d u v t = mix18Piece (alt a) (alt b) (alt c) (alt d) (alt u) (alt v) t := by
  unfold mix18Piece
  simp only [pow_two]
  rfl

theorem lower_eq (a b u v t n p q : ℕ) :
    lower a b u v t n p q = item a b u v t n p q := by
  unfold lower
  simp only [atLane_eq,lowCost_eq]
  rfl

theorem fastCharge_eq {k i t : ℕ} {p q : Bin} {r : ℕ}
    (hi : i < 18) (ht : 400 ≤ t) (ht' : t ≤ 600) (hp : p.val < 4)
    (hq : q.val < 4) (hr : r ≤ 120) :
    fastCharge k i t p q r = charge k i t p q r := by
  unfold fastCharge charge
  rw [ite_eq_left ⟨hi,ht,ht',hp,hq⟩,min_eq_left hr]
  simp only [fastMass_eq,run,lower_eq]
  rfl

def smallCharge (k i t : ℕ) (p q : Bin) (r : ℕ) :=
  if i < 18 ∧ 400 ≤ t ∧ t ≤ 600 ∧ p.val < 4 ∧ q.val < 4 then
    fastCharge k i t p q (min r 120)
  else 0

theorem smallCharge_eq (k i t : ℕ) (p q : Bin) (r : ℕ) :
    smallCharge k i t p q r = charge k i t p q r := by
  unfold smallCharge
  split
  · rename_i h
    rw [fastCharge_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 (min_le_right _ _)]
    simp only [charge,min_assoc,min_self]
  · rename_i h
    simp only [charge,h,ite_false]

noncomputable def fastWord (k i : ℕ) (g : ℤ) (radius : ℕ → ℕ) :=
  fields 1073 fun l =>
    match bucket g, tag l with
    | some p, some u => smallCharge k i (gap l).toNat p u (radius (gap l).toNat)
    | _, _ => 0

theorem fastWord_eq (k i : ℕ) (g : ℤ) (radius : ℕ → ℕ) :
    fastWord k i g radius = word k i g radius := by
  unfold fastWord word
  congr 1
  funext l
  unfold amount
  cases bucket g <;> cases tag l <;> simp only [smallCharge_eq]

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Mixed
