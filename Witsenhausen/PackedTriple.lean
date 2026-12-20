module
public import Witsenhausen.FastMass
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
namespace Tri

def Span (t : ℕ) := t ≤ 27 ∨ 400 ≤ t ∧ t ≤ 640

def sq (t : ℕ) := (if 160 ≤ t then t else t-1)^2
def cr (g t : ℕ) := (if 160 ≤ t then 2 else 1)*(t-1)*(g-1)
def length (t : ℕ) := if 160 ≤ t then 140 else 160

def eval (x y z g t : ℕ) :=
  let c := x*z/(x+y+z+6144)
  sq t * (c*z/(y+z+4096)) + cr g t*c

theorem eval_le {X Y Z : FixedMass} {x y z : ℕ}
    (hx : x ≤ X.1 ∧ 0 < X.2 ∧ X.2 ≤ x+2048)
    (hy : y ≤ Y.1 ∧ 0 < Y.2 ∧ Y.2 ≤ y+2048)
    (hz : z ≤ Z.1 ∧ 0 < Z.2 ∧ Z.2 ≤ z+2048) (g t : ℕ) :
    eval x y z g t ≤ sq t * (cell X Y Z).1 + cr g t * (cell X Y Z).2 := by
  have c : x*z/(x+y+z+6144) ≤ X.1*Z.1/(X.2+Y.2+Z.2) :=
    (Nat.div_le_div_right (Nat.mul_le_mul hx.1 hz.1)).trans
      (Nat.div_le_div_left (by omega) (by omega))
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.div_le_div_right
    (Nat.mul_le_mul c hz.1)).trans (Nat.div_le_div_left (by omega) (by omega))))
    (Nat.mul_le_mul_left _ c)

def atWord (v x : ℕ) := Nat.land (Nat.shiftRight x (Nat.mul 64 v)) 18446744073709551615

theorem atWord_eq (v x : ℕ) : atWord v x = lane v x := Nat.and_two_pow_sub_one_eq_mod _ 64

def item (U A B g t n : ℕ) :=
  let r := 8*n+4
  let l := if 160 ≤ t then 0 else 640
  eval (atWord (gap (r+2*g) l) U) (atWord (gap r l) A) (atWord (gap r (l+2*t)) B) g t

def original (M : ℕ → ℕ → FixedMass) (u a b g t n : ℕ) :=
  let i := meshIndex ((t:ℚ)/80) n
  cell (M u (2*(i+g).natAbs)) (M a (2*i.natAbs)) (M b (2*(i-t).natAbs))

theorem length_eq (t : ℕ) : length t = countQ ((t:ℚ)/80) := by
  have hh : 2 ≤ (t:ℚ)/80 ↔ 160 ≤ t := by rw [le_div_iff₀ (by norm_num)];norm_num
  simp [length,countQ,hh]

theorem item_le {k u a b g t n : ℕ} (hk : k ≤ 40) (hu : u < 19) (ha : a < 19)
    (hb : b < 19) (hg : g ≤ 27) (ht : Span t) (hn : n < length t) :
    item (fastMass k u) (fastMass k a) (fastMass k b) g t n ≤
      sq t*(original (mass18 k) u a b g t n).1 + cr g t*(original (mass18 k) u a b g t n).2 := by
  have hh : 2 ≤ (t:ℚ)/80 ↔ 160 ≤ t := by rw [le_div_iff₀ (by norm_num)];norm_num
  let i := meshIndex ((t:ℚ)/80) n
  let l := if 160 ≤ t then 0 else 640
  have e : 2*i = (8*n+4:ℤ) - (l:ℤ) := by
    unfold i meshIndex l
    simp only [hh]
    split <;> omega
  simp only [item,fastMass_eq,atWord_eq]
  rw [show gap (8*n+4+2*g) l = 2*(i+g).natAbs by unfold gap;omega,
      show gap (8*n+4) l = 2*i.natAbs by unfold gap;omega,
      show gap (8*n+4) (l+2*t) = 2*(i-t).natAbs by unfold gap;omega]
  unfold length at hn
  unfold Span at ht
  have hl : l = 0 ∨ l = 640 := by unfold l; split <;>simp
  have he : 160 ≤ t → l = 0 := by intro h; simp [l,h]
  apply eval_le
  all_goals apply massWord_ok _ _ hk (by omega) _ (by split at hn <;> omega)


noncomputable def weighted (U A C g t start count : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun r acc => Nat.add acc (item U A C g t (start+r))) count

theorem sum_le {k u a b g t : ℕ} (hk : k ≤ 40) (hu : u < 19) (ha : a < 19)
    (hb : b < 19) (hg : g ≤ 27) (ht : Span t) (start count : ℕ) (hend : start+count ≤ length t) :
    weighted (fastMass k u) (fastMass k a) (fastMass k b) g t start count ≤
      sq t*(sum18 (mass18 k) u a b g t).1 + cr g t*(sum18 (mass18 k) u a b g t).2 := by
  let f := original (mass18 k) u a b g t
  let v (n : ℕ) := sq t*(totalPair f n).1 + cr g t*(totalPair f n).2
  have vs (n : ℕ) : v (n+1) = v n + (sq t*(f n).1 + cr g t*(f n).2) := by
    simp only [v,totalPair,Prod.fst_add,Prod.snd_add,Nat.mul_add]
    omega
  have mono : Monotone v := monotone_nat_of_le_succ (fun n => by rw [vs];omega)
  refine le_trans ?_ (show v (start+count) ≤ v (countQ ((t:ℚ)/80)) from mono (hend.trans_eq (length_eq t)))
  induction count with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [← Nat.add_assoc,vs]
    exact Nat.add_le_add (ih (by omega)) (item_le hk hu ha hb hg ht (by omega))

end Tri
end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
