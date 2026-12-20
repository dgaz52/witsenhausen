module
public import Witsenhausen.PotentialPath
public import Witsenhausen.PackedEdges
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
open DP Batch

/-! Simultaneous comparison for the sparse correction terms. The first
269 fields contain all ordinary gap entries, followed by four blocks
of 201 fields for the mixed terms. Only the first 17 fields can earn
a bonus from the preceding mixed term. -/

def index (t : ℤ) : Option Bin → ℕ
  | none => if t ≤ 27 then t.toNat else 28 + (t - 400).toNat
  | some p => 269 + 201*p.val + (t - 400).toNat

def gap (i : ℕ) : ℤ :=
  if i < 28 then i else if i < 269 then 400 + (i - 28 : ℕ) else
    400 + ((i - 269) % 201 : ℕ)

def tag (i : ℕ) : Option Bin :=
  if i < 269 then none else some ⟨((i - 269) / 201) % 8, by omega⟩

theorem index_spec {t : ℤ} {q : Option Bin} {j : ℕ} (ht : window t) (hq : allowed j t q) :
    index t q < 1073 ∧ gap (index t q) = t ∧ tag (index t q) = q := by
  unfold window at ht
  cases q with
  | none =>
    have hi : index t none < 269 := by simp only [index]; split <;> omega
    rw [tag,ite_eq_left hi,gap,ite_eq_left hi]
    refine ⟨by omega,?_,rfl⟩
    simp only [index]
    split_ifs <;> omega
  | some p =>
    change activeBin j t p at hq
    unfold activeBin at hq
    have hi : 269 ≤ index t (some p) := by simp [index]; omega
    rw [tag, ite_eq_right (by omega),gap, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [index, Option.some.injEq,Fin.ext_iff]
    omega

noncomputable def fields (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  vector (fun k => min (2^61-1) (f k)) n

theorem fields_spec (n i : ℕ) (f : ℕ → ℕ) :
    lane i (fields n f) = if i < n then min (2^61-1) (f i) else 0 := by
  induction n generalizing i f with
  | zero => simp [fields,vector,lane]
  | succ n ih =>
    have hv : min (2^61-1) (f 0) < 2^64 := by omega
    rw [fields,vector_step,lane_lor]
    cases i with
    | zero => rw [lane_of_lt hv,lane_zero_shiftLeft64,Nat.or_zero,ite_eq_left (by omega)]
    | succ i =>
      rw [lane_succ_of_lt i hv,Nat.zero_or,lane_shiftLeft64]
      simpa only [fields,Nat.succ_lt_succ_iff] using ih i (fun k => f (k+1))

theorem fields_lt (n i : ℕ) (f : ℕ → ℕ) : lane i (fields n f) < 2^61 := by
  rw [fields_spec]
  split <;> omega

noncomputable def request (P : Labels) (j : ℕ) (b : Symbol) :=
  fields 1073 fun i => extra P j b (gap i) (tag i)

noncomputable def interaction (T : Tables) (j : ℕ) (g : ℤ) :=
  fields 1073 fun i => triple T (j+2) g (gap i) + four T (j+2) g (gap i) (tag i)

noncomputable def increment (P : Labels) (j : ℕ) (a : Symbol) (g : ℤ) :=
  fields 17 fun i => extra P j a g (bucket i) - extra P j a g none

noncomputable def spread (v : ℕ) := laneRepL (min (2^61-1) v) 1073

theorem spread_lt (v i : ℕ) : lane i (spread v) < 2^61 := by
  rw [spread,lane_laneRepL (by omega)]
  split <;> omega

noncomputable def checkClose (T : Tables) (P : Labels) (j : ℕ) (a b : Symbol) :=
  let g := spacing a b
  let slack := incoming T P j a b none - P.base (j+1) b
  Nat.ble (P.cap (j+1) b) (2^61-1) &&
    below 1073 (request P (j+1) b) (spread slack + increment P j a g + interaction T j g)

theorem increment_le (P : Labels) (j : ℕ) (a : Symbol) (g : ℤ) (i : ℕ) :
    lane i (increment P j a g) ≤ extra P j a g (bucket (gap i)) - extra P j a g none := by
  rw [increment,fields_spec]
  split
  · rename_i hi
    rw [gap,ite_eq_left (by omega)]
    exact min_le_right _ _
  · exact Nat.zero_le _

theorem coverage {T : Tables} {P : Labels} {j : ℕ} {a b : Symbol}
    (h : checkClose T P j a b = true) (i : ℕ) (hi : i < 1073) :
    extra P (j+1) b (gap i) (tag i) ≤
      incoming T P j a b none - P.base (j+1) b +
      (extra P j a (spacing a b) (bucket (gap i)) - extra P j a (spacing a b) none) +
      (triple T (j+2) (spacing a b) (gap i) + four T (j+2) (spacing a b) (gap i) (tag i)) := by
  simp only [checkClose,Bool.and_eq_true] at h
  have hc := Nat.le_of_ble_eq_true h.1
  have he := below_sound h.2 i hi
  let g := spacing a b
  let v := incoming T P j a b none - P.base (j+1) b
  have hs (k : ℕ) : lane k (spread v + increment P j a g) =
      lane k (spread v) + lane k (increment P j a g) := by
    apply lane_add
    intro u _
    have := spread_lt v u
    have hx : lane u (increment P j a g) < 2^61 := fields_lt _ _ _
    omega
  change lane i (request P (j+1) b) ≤
    lane i (spread v + increment P j a g + interaction T j g) at he
  rw [lane_add i (fun u _ => by
    rw [hs]
    have := spread_lt v u
    have hx : lane u (increment P j a g) < 2^61 := fields_lt _ _ _
    have hy : lane u (interaction T j g) < 2^61 := fields_lt _ _ _
    omega),hs,request,fields_spec,ite_eq_left hi,
    min_eq_right ((extra_le _ _ _ _ _).trans hc)] at he
  apply he.trans
  refine Nat.add_le_add (Nat.add_le_add ?_ (increment_le _ _ _ _ _)) ?_
  · rw [spread,lane_laneRepL (by omega),ite_eq_left hi]
    exact min_le_right _ _
  · rw [interaction,fields_spec,ite_eq_left hi]
    exact min_le_right _ _

theorem checkClose_sound {T : Tables} {P : Labels} {j : ℕ} {a b : Symbol}
    (hp : P.base (j+1) b ≤ incoming T P j a b none)
    (h : checkClose T P j a b = true) (t : ℤ) (ht : window t)
    (q : Option Bin) (hq : allowed (j+1) t q) :
    P.base (j+1) b + extra P (j+1) b t q ≤ localBound T P j a b t q := by
  obtain ⟨hi,hg,hq'⟩ := index_spec ht hq
  have he := coverage h _ hi
  rw [hg,hq'] at he
  have hinc := incoming_le T P j a b (bucket t)
  unfold localBound
  unfold incoming at *
  omega

theorem packed_certificate {T : Tables} {P : Labels} {goal : ℕ}
    (initial : ∀ b, P.base 0 b ≤ T.effort 0 b)
    (pair : ∀ j < 18, ∀ a b, 0 ≤ spacing a b → P.base (j+1) b ≤ incoming T P j a b none)
    (close : ∀ j < 17, ∀ a b, 0 ≤ spacing a b → near T P j a b →
      checkClose T P j a b = true)
    (finish : ∀ b, goal ≤ P.base 18 b) : Certificate T P goal :=
  ⟨initial,pair,fun j hj a b hg hn _ ht q hq =>
    checkClose_sound (pair j (by omega) a b hg) (close j hj a b hg hn) _ ht q hq,finish⟩

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
