module
public import Witsenhausen.PotentialRaw
public import Witsenhausen.PackedGaussian
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Mixed
open DP Batch

def encl (x : ℕ) (a : FixedMass) :=
  x ≤ a.1 ∧ 0 < a.2 ∧ a.2 ≤ x + 2048

def alt (x : ℕ) : FixedMass := (x, Nat.add x 2048)

private theorem quot {a A b B : ℕ} (ha : a ≤ A) (hb : B ≤ b) (hp : 0 < B) :
    a / b ≤ A / B :=
  (Nat.div_le_div_right ha).trans (Nat.div_le_div_left hb hp)

theorem top_mono {a b u v e A B U V E : ℕ}
    (ha : a ≤ A) (hb : b ≤ B) (hu : u ≤ U) (hv : v ≤ V)
    (he : E ≤ e) (hp : 0 < E) : mixTop a b u v e ≤ mixTop A B U V E := by
  unfold mixTop
  have h (x y X Y : ℕ) (hx : x ≤ X) (hy : y ≤ Y) :
      x*y/e ≤ X*Y/E := quot (Nat.mul_le_mul hx hy) he hp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (h _ _ _ _ (Nat.mul_le_mul_left 2 ha) hb) (Nat.add_le_add ha hb))
    (Nat.mul_le_mul (h _ _ _ _ hu hb) (Nat.add_le_add hb (Nat.mul_le_mul_left 2 ha))))
    (Nat.mul_le_mul (h _ _ _ _ hv ha) (Nat.add_le_add ha (Nat.mul_le_mul_left 2 hb))))
    (Nat.mul_le_mul (h _ _ _ _ hu hv) (Nat.add_le_add ha hb))

theorem cell_mono {a b c d u v : ℕ} {A B C D U V : FixedMass}
    (ha : encl a A) (hb : encl b B) (hc : encl c C) (hd : encl d D)
    (hu : encl u U) (hv : encl v V) (j : ℕ) :
    mix18Piece (alt a) (alt b) (alt c) (alt d) (alt u) (alt v) j ≤
      mix18Piece A B C D U V j := by
  have hz : C.2+D.2 ≤ (alt c).2+(alt d).2 := Nat.add_le_add hc.2.2 hd.2.2
  have hp : 0 < C.2+D.2 := Nat.add_pos_left hc.2.1 _
  have hu' : U.2 ≤ (alt u).2 := hu.2.2
  have hv' : V.2 ≤ (alt v).2 := hv.2.2
  have htop := top_mono ha.1 hb.1 hu.1 hv.1
    (Nat.add_le_add (Nat.add_le_add hz hu') hv') (by omega)
  have hr := quot (Nat.mul_le_mul (quot htop hz hp) hu.1)
    (Nat.add_le_add hz hu') (by omega)
  have hs := quot (Nat.mul_le_mul hr hv.1) (Nat.add_le_add hz hv') (by omega)
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hs)

def item (a b u v t n p q : ℕ) : ℕ :=
  let l := Nat.sub (Nat.add t (Nat.mul 2 n)) 239
  let r := Nat.sub (Nat.add t 239) (Nat.mul 2 n)
  mix18Piece (alt (lane (l+2) a)) (alt (lane (r+2) b))
    (alt (lane (l-2) a)) (alt (lane (r-2) b))
    (alt (lane (l+p) u)) (alt (lane (r+q) v)) t

def offset (p : Bin) := 2*(binEnd p).toNat+4

theorem offset_le (p : Bin) : offset p ≤ 148 := by
  unfold offset binEnd
  split_ifs <;> decide

noncomputable def sample (k i t : ℕ) (p q : Bin) (n : ℕ) :=
  item (massWord k (i-1)) (massWord k i) (massWord k (i-2)) (massWord k (i+1))
    t n (offset p) (offset q)

theorem sample_le {k i t n : ℕ} (hk : k ≤ 40) (hi : i < 18) (ht : t ≤ 600)
    (hn : n < 240) (p q : Bin) :
    sample k i t p q n ≤ mix18Item (mass18 k) i t p q n := by
  let l := t+2*n-239
  let r := t+239-2*n
  have hu := offset_le p
  have hv := offset_le q
  have h (j s : ℕ) (hj : j < 19) (hs : s < 1883) :
      encl (lane s (massWord k j)) (mass18 k j s) := massWord_ok _ _ hk hj _ hs
  have hl : l ≤ 839 := by unfold l; omega
  have hr : r ≤ 839 := by unfold r; omega
  change _ ≤ mix18Piece _ _ _ _ (mass18 k (i-2) (l+2*(binEnd p).toNat+4))
    (mass18 k (i+1) (r+2*(binEnd q).toNat+4)) t
  rw [Nat.add_assoc l _ 4,Nat.add_assoc r _ 4]
  exact cell_mono (h (i-1) (l+2) (by omega) (by omega)) (h i (r+2) (by omega) (by omega))
    (h (i-1) (l-2) (by omega) (by omega)) (h i (r-2) (by omega) (by omega))
    (h (i-2) (l+offset p) (by omega) (by omega))
    (h (i+1) (r+offset q) (by omega) (by omega)) t

noncomputable def block (k i t : ℕ) (p q : Bin) (lo n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun r acc => Nat.add acc (sample k i t p q (Nat.add lo r))) n

private theorem total_mono (f : ℕ → ℕ) : Monotone (total f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total]
  exact Nat.le_add_right _ _

theorem block_le {k i t lo n : ℕ} (hk : k ≤ 40) (hi : i < 18) (ht : t ≤ 600)
    (hn : lo+n ≤ 240) (p q : Bin) :
    block k i t p q lo n ≤ total (mix18Item (mass18 k) i t p q) (lo+n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change block k i t p q lo n + sample k i t p q (lo+n) ≤
      total (mix18Item (mass18 k) i t p q) (lo+n+1)
    rw [total]
    exact Nat.add_le_add (ih (by omega)) (sample_le hk hi ht (by omega) p q)

noncomputable def charge (k i t : ℕ) (p q : Bin) (r : ℕ) :=
  if i < 18 ∧ 400 ≤ t ∧ t ≤ 600 ∧ p.val < 4 ∧ q.val < 4 then
    let d := min r 120
    block k i t p q (120-d) (2*d) / 10^6
  else 0

private theorem table {k i t : ℕ} {p q : Bin}
    (hi : 1 ≤ i ∧ 320 ≤ t) (hk' : Grid.Sparse.keepMixed t p q = true) :
    mix18 (mass18 k) i t p q = (nodeData k).mixed i t p q := by
  change _ = if Grid.Sparse.keepMixed t p q then
    (if 1 ≤ i ∧ 320 ≤ t then mix18 (smallRows k) i t p q else 0) else 0
  rw [ite_eq_left hk',ite_eq_left hi,smallRows_eq]

private theorem core {k i t lo n : ℕ} (hk : k ≤ 40) (hi : i < 18) (ht : t ≤ 600)
    (hn : lo+n ≤ 240) (p q : Bin) :
    block k i t p q lo n / 10^6 ≤ mix18 (mass18 k) i t p q := by
  have hl := block_le hk hi ht hn p q
  have hr := total_mono (mix18Item (mass18 k) i t p q) hn
  exact Nat.div_le_div_right (hl.trans hr)

theorem charge_le {k i : ℕ} (hk : k ≤ 40) (hi : 2 ≤ i) (t : ℕ) (p q : Bin) (r : ℕ) :
    charge k i t p q r ≤ (nodeData k).mixed i t p q := by
  unfold charge
  split
  · rename_i hm
    have hk' : Grid.Sparse.keepMixed t p q = true := by
      simp only [Grid.Sparse.keepMixed,decide_eq_true_eq]; omega
    have hn : 120-min r 120+2*min r 120 ≤ 240 := by omega
    exact (core hk hm.1 hm.2.2.1 hn p q).trans_eq (table (by omega) hk')
  · exact Nat.zero_le _

noncomputable def amount (k i : ℕ) (g t : ℤ) (q : Option Bin) (r : ℕ) :=
  match bucket g, q with
  | some p, some u => charge k i t.toNat p u r
  | _, _ => 0

theorem amount_le {k i : ℕ} (hk : k ≤ 40) (hi : 2 ≤ i) (g t : ℤ) (q : Option Bin)
    (r : ℕ) : amount k i g t q r ≤ four (nodeData k) i g t q := by
  unfold four
  split
  · unfold amount
    cases bucket g <;> cases q
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact charge_le hk hi _ _ _ _
  · unfold amount
    cases bucket g <;> cases q
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · dsimp only
      unfold charge
      split <;> omega

noncomputable def word (k i : ℕ) (g : ℤ) (radius : ℕ → ℕ) :=
  fields 1073 fun l => amount k i g (gap l) (tag l) (radius (gap l).toNat)

theorem word_le {k i : ℕ} (hk : k ≤ 40) (hi : 2 ≤ i) (g : ℤ)
    (radius : ℕ → ℕ) (l : ℕ) :
    lane l (word k i g radius) ≤ four (nodeData k) i g (gap l) (tag l) := by
  rw [word,fields_spec]
  split
  · exact (min_le_right _ _).trans (amount_le hk hi _ _ _ _)
  · exact Nat.zero_le _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Mixed
