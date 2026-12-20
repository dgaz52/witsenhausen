module
public import Witsenhausen.FastBinaryJoin
@[expose] public section

/-! One signed pair of eight-moment vectors per positive quadrature position.
The packed output is independent of the target knot. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
open Batch

def bundle (x y : ℕ) :=
  let z := Nat.add (Nat.add x y) 32768
  let a := Nat.div (Nat.mul x y) z
  let b := Nat.div (Nat.mul a y) z
  let c := Nat.div (Nat.mul b y) z
  let d := Nat.div (Nat.mul c y) z
  let e := Nat.div (Nat.mul d y) z
  let f := Nat.div (Nat.mul e y) z
  let g := Nat.div (Nat.mul f y) z
  let h := Nat.div (Nat.mul g y) z
  let t := 1208925819614629174706176
  Nat.add a (Nat.mul t (Nat.add b (Nat.mul t (Nat.add c (Nat.mul t (Nat.add d
    (Nat.mul t (Nat.add e (Nat.mul t (Nat.add f (Nat.mul t (Nat.add g
    (Nat.mul t h)))))))))))))

theorem bundle_eq (x y : ℕ) : bundle x y = join 8 (features x y) := by
  simp only [join,features,moment,Nat.mul_zero,Nat.add_zero]
  rfl

def readLane (u a : ℕ) := Nat.sub (Nat.land (Nat.shiftRight a u) 18446744073709551615) 4

theorem readLane_eq (i j : ℕ) : readLane (64*j) (massWord 0 i) = reference i j := by
  have hm (x : ℕ) : Nat.land (Nat.shiftRight x (64*j)) 18446744073709551615 = lane j x :=
    Nat.and_two_pow_sub_one_eq_mod _ 64
  rw [readLane,hm]
  rfl

def duoCode (a b j m : ℕ) :=
  let s := Nat.mul 64 j
  let u := Nat.add (Nat.mul 128 m) 64
  let v := Nat.add (Nat.sub s u) (Nat.sub u s)
  let w := Nat.add s u
  Nat.add (bundle (readLane v a) (readLane w b)) (bundle (readLane w a) (readLane v b))

theorem duoCode_eq (i j m : ℕ) :
    duoCode (massWord 0 (i-1)) (massWord 0 i) j m = join 8 (duo i j m) := by
  have hv : Nat.add (Nat.sub (Nat.mul 64 j) (Nat.add (Nat.mul 128 m) 64))
      (Nat.sub (Nat.add (Nat.mul 128 m) 64) (Nat.mul 64 j)) = 64 * gap j (2*m+1) := by
    change 64*j-(128*m+64)+(128*m+64-64*j) = _
    unfold gap
    omega
  have hw : Nat.add (Nat.mul 64 j) (Nat.add (Nat.mul 128 m) 64) = 64 * (j+(2*m+1)) := by
    change 64*j+(128*m+64) = _
    omega
  unfold duoCode duo
  dsimp only
  rw [hv,hw,readLane_eq,readLane_eq,readLane_eq,readLane_eq,bundle_eq,bundle_eq,join_add]
  rfl

noncomputable def blocks (a b j n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun m r => Nat.add r (duoCode a b j m)) n

theorem blocks_eq (i j n : ℕ) :
    blocks (massWord 0 (i-1)) (massWord 0 i) j n = join 8 (aggregate i j n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change blocks _ _ j n + duoCode _ _ j n = _
    rw [ih,duoCode_eq,← join_add]
    rfl

noncomputable def shared (i j : ℕ) :=
  blocks (massWord 0 (i-1)) (massWord 0 i) j (radius j)

noncomputable def reuse (k i j : ℕ) := recover k i j 8 (fieldAt (shared i j))

theorem reuse_le (k i j : ℕ) (hk : k ≤ 40) (hi : i < 19) :
    reuse k i j ≤ binary18 (mass18 k) i j := by
  rw [reuse,shared,blocks_eq,recover_join _ _ _ _ (fun r => aggregate_lt _ _ _ r (by
    unfold radius
    split_ifs <;> decide))]
  exact recover_le k i j 8 hk hi

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
