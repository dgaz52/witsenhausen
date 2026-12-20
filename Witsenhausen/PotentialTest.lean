module
public import Witsenhausen.PotentialRaw
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Raw
open DP Batch

def readField (j cap row : ℕ) (g : ℤ) (q : Option Bin) :=
  if j = 0 ∨ ¬window g then 0 else
    let ordinary := lane (index g none) row
    min cap (ordinary + match q with
      | none => 0
      | some p => if activeBin j g p then lane (index g (some p)) row - ordinary else 0)

theorem readField_eq (R : Raw) (j : ℕ) (a : Symbol) (g : ℤ) (q : Option Bin) :
    readField j (R.cap j a) (R.row j a) g q = extra R.labels j a g q := by
  simp only [readField,extra,labels]
  split
  · rfl
  · rename_i h
    have ht : window g := by exact of_not_not fun e => h (Or.inr e)
    rw [Int.toNat_of_nonneg ht.1]
    cases q <;> rfl

noncomputable def old (j cap row : ℕ) (g : ℤ) :=
  if j = 0 ∨ g < 400 ∨ 600 < g then 0 else
    fields 17 fun l => readField j cap row g (bucket l) - readField j cap row g none

theorem old_lt (j cap row : ℕ) (g : ℤ) (l : ℕ) : lane l (old j cap row g) < 2^61 := by
  unfold old
  split
  · simp [lane]
  · exact fields_lt _ _ _

theorem old_le (R : Raw) (j : ℕ) (a : Symbol) (g : ℤ) (l : ℕ) :
    lane l (old j (R.cap j a) (R.row j a) g) ≤
      extra R.labels j a g (bucket (gap l)) - extra R.labels j a g none := by
  unfold old
  split
  · simp [lane]
  · simp only [readField_eq]
    exact increment_le _ _ _ _ _

/-- Test packed transition costs after separately bounding the base fee,
the triple interactions and the mixed interactions. Both packed inputs
may omit any subset of fields by zeroing those fields. -/
noncomputable def test (prev next fee cap row out tw mw j : ℕ) (g : ℤ) : Bool :=
  let received := Nat.add (Nat.add prev (readField j cap row g none)) fee
  let d := Nat.sub received next
  Nat.ble next received && below 1073 out
    (Nat.mul (laneRepL 1 1073) (min (2^61-1) d) + old j cap row g + (tw + mw))

private theorem bound4 {x y z d : ℕ} (hx : ∀ i < 1073, lane i x < 2^61)
    (hy : ∀ i < 1073, lane i y < 2^61) (hz : ∀ i < 1073, lane i z < 2^61)
    (i : ℕ) (hi : i < 1073) :
    lane i (spread d + x + (y + z)) ≤ d + lane i x + (lane i y + lane i z) := by
  have ha (l : ℕ) (hl : l < 1073) :
      lane l (spread d + x) = lane l (spread d) + lane l x :=
    lane_add l fun u hu => by
      have := spread_lt d u
      have := hx u (by omega)
      omega
  have hb (l : ℕ) (hl : l < 1073) :
      lane l (y + z) = lane l y + lane l z :=
    lane_add l fun u hu => by
      have := hy u (by omega)
      have := hz u (by omega)
      omega
  rw [lane_add i (fun u hu => by
    have h : u < 1073 := by omega
    rw [ha u h,hb u h]
    have := spread_lt d u
    have := hx u h
    have := hy u h
    have := hz u h
    omega),ha i hi,hb i hi,spread,lane_laneRepL (by omega),ite_eq_left hi]
  exact Nat.add_le_add_right (Nat.add_le_add_right (min_le_right _ _) _) _

variable {R : Raw} {T : Tables} {j : ℕ} {a b : Symbol} {fee tw mw : ℕ}

def tripleOk (T : Tables) (j : ℕ) (g : ℤ) (tw : ℕ) : Prop :=
  ∀ l < 1073, lane l tw < 2^61 ∧ lane l tw ≤ triple T (j+2) g (gap l)

def mixedOk (T : Tables) (j : ℕ) (g : ℤ) (mw : ℕ) : Prop :=
  ∀ l < 1073, lane l mw < 2^61 ∧ lane l mw ≤ four T (j+2) g (gap l) (tag l)

theorem tripleOk.mask (h : tripleOk T j (spacing a b) tw) (mask : ℕ) :
    tripleOk T j (spacing a b) (tw &&& mask) := by
  intro l hl
  rw [lane_land]
  exact ⟨lt_of_le_of_lt Nat.and_le_left (h l hl).1,Nat.and_le_left.trans (h l hl).2⟩

theorem mixedOk.mask (h : mixedOk T j (spacing a b) mw) (mask : ℕ) :
    mixedOk T j (spacing a b) (mw &&& mask) := by
  intro l hl
  rw [lane_land]
  exact ⟨lt_of_le_of_lt Nat.and_le_left (h l hl).1,Nat.and_le_left.trans (h l hl).2⟩

theorem test_field
    (hf : fee ≤ DP.common T (j+1) a b)
    (htw : tripleOk T j (spacing a b) tw)
    (hmw : mixedOk T j (spacing a b) mw)
    (h : test (R.base j a) (R.base (j+1) b) fee (R.cap j a) (R.row j a)
        (R.row (j+1) b) tw mw j (spacing a b) = true)
    (t : ℤ) (ht : window t) (q : Option Bin) (hq : allowed (j+1) t q) :
    R.base (j+1) b + lane (index t q) (R.row (j+1) b) ≤ localBound T R.labels j a b t q := by
  obtain ⟨hi,hg,hq'⟩ := index_spec ht hq
  let i := index t q
  let g := spacing a b
  let r := R.base j a + extra R.labels j a g none + fee
  let d := r - R.base (j+1) b
  simp only [test,readField_eq,Bool.and_eq_true] at h
  have hp : R.base (j+1) b ≤ r := Nat.le_of_ble_eq_true h.1
  have he := below_sound h.2 i hi
  change lane i (R.row (j+1) b) ≤
    lane i (laneRepL 1 1073 * min (2^61-1) d +
      old j (R.cap j a) (R.row j a) g + (tw + mw)) at he
  rw [← laneRepL_scalar (by omega : min (2^61-1) d < 2^64)] at he
  have hb := bound4 (d:=d) (x:=old j (R.cap j a) (R.row j a) g) (y:=tw) (z:=mw)
    (fun l _ => old_lt _ _ _ _ _) (fun l hl => (htw l hl).1) (fun l hl => (hmw l hl).1) i hi
  have hl := he.trans (hb.trans (Nat.add_le_add
    (Nat.add_le_add_left (old_le R j a g i) _) (Nat.add_le_add (htw i hi).2 (hmw i hi).2)))
  change gap i = t at hg
  change tag i = q at hq'
  rw [hg,hq'] at hl
  have hinc := incoming_le T R.labels j a b (bucket t)
  unfold localBound
  dsimp only [d,r,g,i] at hl hp
  unfold incoming at hinc ⊢
  rw [show R.labels.base j a = R.base j a by rfl] at hinc ⊢
  omega

theorem test_sound
    (hf : fee ≤ DP.common T (j+1) a b)
    (htw : tripleOk T j (spacing a b) tw)
    (hmw : mixedOk T j (spacing a b) mw)
    (h : test (R.base j a) (R.base (j+1) b) fee (R.cap j a) (R.row j a)
        (R.row (j+1) b) tw mw j (spacing a b) = true)
    (t : ℤ) (ht : window t) (q : Option Bin) (hq : allowed (j+1) t q) :
    R.base (j+1) b + extra R.labels (j+1) b t q ≤
      localBound T R.labels j a b t q := by
  have he := test_field hf htw hmw h t ht q hq
  have hn := test_field hf htw hmw h t ht none trivial
  have hl : localBound T R.labels j a b t none ≤ localBound T R.labels j a b t q := by
    have hz : four T (j+2) (spacing a b) t none = 0 := by
      unfold four
      split
      · cases bucket (spacing a b) <;> rfl
      · rfl
    unfold localBound
    rw [hz]
    exact Nat.add_le_add_left (Nat.zero_le _) _
  have h₀ := hn.trans hl
  have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.1
  unfold labels at he h₀
  cases q with
  | none =>
    simp only [extra,labels,Nat.succ_ne_zero,ht,not_true_eq_false,or_self,ite_false,ht',Nat.add_zero]
    omega
  | some p =>
    change activeBin (j+1) t p at hq
    simp only [extra,labels,Nat.succ_ne_zero,ht,not_true_eq_false,or_self,ite_false,ht',hq,ite_true]
    omega

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Raw
